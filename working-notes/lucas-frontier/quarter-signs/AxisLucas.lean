import FieldBudget
import AxisScale
import OAI.NumberTheory.Transcendence.Exponential.RR.FieldSpanningCost
import Mathlib.RingTheory.Localization.AsSubring

noncomputable section
namespace Granville
open Real NumberField Module LucasContact BoxSplit
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open OAI.NumberTheory.Transcendence.Exponential.RR.K.SpanCost
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {P Q : ℤ} {m : ℕ}

lemma discr_tight (a : FieldData P Q m K) (hp : Admissible P Q) (hm : 0 < m)
    (span : ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:K) a.z m))) :
    rootDiscr K ≤ exp (4 * (1 + ht a.g + log (finrank ℚ K))) := by
  classical
  obtain ⟨f,hf,hs,hl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    (Set.range (products (a.a:K) a.z m))
  let b := Basis.mk hl (show ⊤ ≤ Submodule.span ℚ (Set.range f) by rw [hs]; exact span)
  have h : 0 ≤ ht a.g := by linarith [a.hsmall]
  have hz := a.zpow
  have hi (i) : IsIntegral ℤ (b i) := by
    obtain ⟨⟨r,j⟩,hj⟩ := hf i
    rw [show b i = f i from Basis.mk_apply _ _ _, ← hj]
    have z := (int_unity hm hz).pow j.val
    cases r
    · exact z
    · exact a.a.property.mul z
  have hb (σ : K →ₐ[ℚ] ℂ) (i) : ‖σ (b i)‖ ≤ exp (ht a.g) := by
    have unit : ‖σ a.z‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp
      rw [← norm_pow, ← map_pow,hz,map_one,norm_one,one_pow]
    obtain ⟨⟨r,j⟩,hj⟩ := hf i
    rw [show b i = f i from Basis.mk_apply _ _ _, ← hj]
    cases r
    · simpa [products,map_pow,norm_pow,unit] using one_le_exp h
    · have aa : ‖σ (a.a:K)‖ ≤ exp (ht a.g) :=
        (le_max_left ..).trans_eq (a.M_eq hp (InfinitePlace.mk σ.toRingHom))
      simpa [products,map_pow,norm_pow,norm_mul,unit] using aa
  have hu := discr_bound b hi (exp_pos _) hb
  have ht : log (rootDiscr K) = OAI.NumberTheory.Vojta.normalizedLogDiscriminant K := by
    simp [OAI.NumberTheory.Vojta.normalizedLogDiscriminant, log_rootDiscr]
  rw [← ht,log_exp] at hu
  apply (log_le_iff_le_exp (zero_lt_one.trans_le (root_one_le K))).mp
  linarith [log_nonneg (Nat.one_le_cast.mpr (show 1 ≤ finrank ℚ K from Module.finrank_pos))]

/-- Algebraic shift in the actual localization. The same polynomials
    and shift work for the whole field, including all replacements. -/
theorem lucasJets (a : FieldData P Q m K) (hp : Admissible P Q) (hm : 0 < m)
    (span : ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:K) a.z m)))
    {s : ℕ} (hs : 10^6 ≤ (s:ℝ)) :
    let n := finrank ℚ K
    let H := (s:ℝ)^9 * (2 * n)^8 * (1 + ht a.g + log n)
    ∃ (d x : 𝓞 K) (R : Subalgebra (𝓞 K) K) (t : R) (f : 𝓞 K →+ MvPolynomial (Fin 1) ℤ),
      d ≠ 0 ∧ IsLocalization.Away d R ∧
      algebraMap (𝓞 K) R d * t = algebraMap (𝓞 K) R x ∧
      (∀ v : InfinitePlace K, v (x:K) ≤ exp H ∧ v (d:K) ≤ exp H) ∧
      (∀ y, (f y).totalDegree ≤ s*(s*n)+s+1) ∧
      (∀ (y : 𝓞 K) (J : ℝ), (∀ v : InfinitePlace K, v (y:K) ≤ exp J) →
        ‖f y‖ ≤ exp (J + H)) ∧
      ∀ y, Jet s (f y) (fun _ => t) (algebraMap (𝓞 K) R y) := by
  intro n H
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Module.finrank_pos
  have hf : 1 ≤ 1 + ht a.g + log n := by linarith [a.hsmall,log_nonneg hn]
  obtain ⟨d,x,f,hd,bd,bx,deg,bf,hj⟩ := scaledJets K hs hf (discr_tight a hp hm span)
  have dn : (d:𝓞 K) ≠ 0 := by exact_mod_cast hd
  let R := Localization.subalgebra K _ (Submonoid.powers_le.mpr
    (show (d:𝓞 K) ∈ (𝓞 K)⁰ from mem_nonZeroDivisors_of_ne_zero dn))
  let φ := algebraMap (𝓞 K) R
  have unit : IsUnit (φ (d:𝓞 K)) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_intCast] at unit
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp unit
  let t := v * φ x
  have he : (d:R) * t = φ x := by unfold t; rw [← mul_assoc, hv, one_mul]
  refine ⟨d,x,R,t,f,dn,inferInstance,?_,?_,deg,bf,hj R φ unit t he⟩
  · rw [map_intCast]
    exact he
  intro w
  refine ⟨bx w,?_⟩
  change w (algebraMap (𝓞 K) K (d:𝓞 K)) ≤ _
  rw [map_intCast, w.map_intCast]
  exact bd

#print axioms lucasJets
end Granville
