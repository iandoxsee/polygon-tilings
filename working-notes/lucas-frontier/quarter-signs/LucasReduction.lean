import SmallField
import FieldDiscriminant
import RootHeight

open NumberField Real Module Submodule
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Unbounded
noncomputable section
namespace Granville
variable {K : Type} [Field K] [NumberField K] {P Q : ℤ} {m : ℕ}

lemma small_degree (t : Small P Q m K) : finrank ℚ K ≤ 2*m := by
  have h : finrank ℚ (Submodule.span ℚ (Set.range (products t.a t.z m))) ≤
      Fintype.card (Bool × Fin m) := finrank_range_le_card _
  have ht : Submodule.span ℚ (Set.range (products t.a t.z m)) = ⊤ := le_antisymm le_top t.full
  rw [ht, finrank_top] at h
  simpa using h

lemma small_disc (t : Small P Q m K) (hm : 0 < m) (H : ℝ) (hH : 1 ≤ H)
    (ha : ∀ v : InfinitePlace K, v t.a ≤ H) :
    normalizedLogDiscriminant K / 2 ≤ log (2*m : ℝ) + log H := by
  classical
  obtain ⟨f,hf,hs,hl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    (Set.range (products t.a t.z m))
  let b := Basis.mk hl (show ⊤ ≤ Submodule.span ℚ (Set.range f) by rw [hs]; exact t.full)
  have hz := (t.prim m).mpr (dvd_refl _)
  have hi (i) : IsIntegral ℤ (b i) := by
    obtain ⟨⟨r,j⟩,hj⟩ := hf i
    rw [show b i = f i from Basis.mk_apply _ _ _, ← hj]
    have h := (int_unity hm hz).pow j.val
    cases r
    · exact h
    · exact (int_root t.ha).mul h
  have hb (σ : K →ₐ[ℚ] ℂ) (i) : ‖σ (b i)‖ ≤ H := by
    have unit : ‖σ t.z‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp
      rw [← norm_pow, ← map_pow,hz,map_one,norm_one,one_pow]
    obtain ⟨⟨r,j⟩,hj⟩ := hf i
    rw [show b i = f i from Basis.mk_apply _ _ _, ← hj]
    cases r
    · simpa [products,map_pow,norm_pow,unit] using hH
    · have aa : ‖σ t.a‖ ≤ H := ha (InfinitePlace.mk σ.toRingHom)
      simpa [products,map_pow,norm_pow,norm_mul,unit] using aa
  apply (discr_bound b hi (zero_lt_one.trans_le hH) hb).trans
  have hp : (0:ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have h : (finrank ℚ K:ℝ) ≤ 2*m := by exact_mod_cast small_degree t
  exact add_le_add_left (log_le_log hp h) _

theorem with_span (P Q : ℤ) (hp : Admissible P Q) (m : ℕ) (hm : 0 < m) :
    ∃ (F : Type) (_inst : Field F) (_nf : NumberField F),
      ∃ a : FieldData P Q m F, ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:F) a.z m)) := by
  obtain ⟨K,hK,hN,⟨t⟩⟩ := build_small P Q hm
  let a : 𝓞 K := ⟨t.a,int_root t.ha⟩
  let b : 𝓞 K := ⟨P-t.a,(isIntegral_intCast P).sub (int_root t.ha)⟩
  have s : (P:K) = (a:K)+b := by change (P:K) = t.a + (P-t.a); ring
  have p : (Q:K) = (a:K)*b := by
    change (Q:K) = t.a * (P-t.a)
    rw [mul_sub,← sq,t.ha]; ring
  have nz : (a:K)*(b:K) ≠ 0 := p ▸ (show (Q:K) ≠ 0 by exact_mod_cast hp.2.1)
  have hb := right_ne_zero_of_mul nz
  obtain ⟨hs,h2⟩ := lower_height hp hb s p
  refine ⟨K,hK,hN,⟨a,b,(a:K)/b,t.z,s,p,(div_mul_cancel₀ _ hb).symm,t.prim,
    ratio_nontorsion hp s p hb,div_ne_zero (left_ne_zero_of_mul nz) hb,hs,h2,
    small_degree t,?_,bad_height hp hb s p⟩,t.full⟩
  let v := Classical.arbitrary (InfinitePlace K)
  let M := max (v (a:K)) (v (b:K))
  have h1 : 1 ≤ M := by
    have e : 2 ≤ M^2 := roots_lower hp s p v
    have m0 : 0 ≤ M := (show 0 ≤ v (a:K) from apply_nonneg _ _).trans (le_max_left _ _)
    nlinarith
  rw [root_height hp.2.2.1 hb s p v]
  exact small_disc t hm M h1 (fun w =>
    (show w (a:K) ≤ max (w (a:K)) (w (b:K)) from le_max_left _ _).trans_eq (inf_max s p w v))

theorem fields : Fields := by
  intro P Q hp m hm
  obtain ⟨K,i,j,a,_⟩ := with_span P Q hp m hm
  exact ⟨K,i,j,⟨a⟩⟩

theorem simple_of_sharp (abc : SharpHigherAbc) :
    ∃ N : ℕ, ∀ P Q, Admissible P Q → ∀ n : ℕ, N ≤ n → LucasContact.SimpleWitness P Q n :=
  simple_eventually abc (from_fields fields)

theorem odd_of_sharp (abc : SharpHigherAbc) :
    ∃ N : ℕ, ∀ P Q, Admissible P Q → ∀ n : ℕ, N ≤ n → LayerPrimitive.HasWitness P Q n :=
  granville abc (from_fields fields)

#print axioms fields
#print axioms simple_of_sharp
#print axioms odd_of_sharp
end Granville
