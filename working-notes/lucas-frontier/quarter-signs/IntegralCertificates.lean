module
public import EffectiveAssembly
public import OAI.NumberTheory.ABC.Witt.Specialization
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Coefficients
public import OAI.NumberTheory.ABC.Rational.ProbesRecord
public import OAI.NumberTheory.ABC.Effective.Line.Nonvanishing
import all OAI.NumberTheory.ABC.Effective.Rational.Certificates
import all OAI.NumberTheory.ABC.Effective.Rational.Replacement
import Mathlib.Tactic.Ring

/- Moving labels, with the lift from algebraic integers proved here.
   Adapts openai/math a2bbc6fd79ca59f967fa6599169d1e688ca75185,
   ABC.Effective.Rational.Certificates (Apache 2.0). -/
namespace OAI.NumberTheory.ABC.Effective.Rational
open ABC ABC.Rational ABC.Witt Filter MvPolynomial

private theorem movingCertificates (P : Param)
    {σ ι : Type} [Fintype σ] [DecidableEq σ] [Finite ι]
    (F : Form σ P.E)
    (T : ℕ) (hT : P.s ^ 6 + 2 ≤ T) (haxis : Fintype.card σ ≤ T) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (z : ι → σ → ℤ),
      (∀ i, IsLabel F (z i)) →
      (∀ i ℓ, (eval (z i) (F.a ℓ) : ZMod p) ≠ 0) →
      ∀ target : ι, HasCert
        (fun i j => (z i j : W p P.s (ZMod p)))
        (fun i ℓ => (F.S P.eps T (P.J T) (z i) ℓ).map Int.cast)
        0 target ((P.s : ℝ) ^ 2 * (T * (p : ℝ) ^ (P.s - 1)))
        (P.rho * (T * (p : ℝ) ^ (P.s - 1))) := by
  have hs : 3 ≤ P.s := by
    exact_mod_cast ((by norm_num : (3 : ℝ) ≤ 10 ^ 10).trans P.s_lower)
  let : NeZero P.s := ⟨by omega⟩
  have hn := Line.nonvanishing P.epos P.ele P.sbig (by omega) hT
  filter_upwards [eventually_gt_atTop P.E, hn] with p hp haux
  intro inst z hz hne i
  let v i ℓ := eval (z i) (F.a ℓ)
  obtain ⟨f, hf, hhit⟩ := haux fromDir fromDir_rightInverse
    (v i 0 : W p P.s (ZMod p)) (v i 1)
    (by rw [map_intCast]; exact hne i 1)
    (direction_ne (v i) (hz i).1 (hne i))
  have hres : HasResidual p P.s F P.eps P.rho T z i := by
    refine residual_of_stability Vanishing.stability ?_ F hp (fun j => (hz j).1) hf hhit
    exact P.rho_small.trans (by linarith only [P.epos])
  exact splitLemma hres hs P.rho_pos.le (P.rho_le.trans (by linarith only [P.ele])) haxis


end OAI.NumberTheory.ABC.Effective.Rational

namespace OAI.NumberTheory.Lucas
open ABC ABC.Rational ABC.Rational.Probes ABC.Effective.Rational ABC.Witt
open Vojta.Unbounded.LinearForms.AlgebraicTransport
open Filter MvPolynomial NumberField
open OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type} {E : ℕ}
noncomputable section

/-- Rescaling the three entries independently while keeping all coordinates
    unchanged in any quotient where the three multipliers are one. -/
@[expose] public def Scalable (F : Form σ E) : Prop :=
  ∀ (y : σ → ℤ) (u : Fin 3 → ℤ), ∃ z : σ → ℤ,
    (∀ i, eval z (F.a i) = u i * eval y (F.a i)) ∧
    ∀ j, z j = y j ∨ ∃ i, z j = u i * y j

public theorem digitsScalable {P : Param} (c : P.Code) : Scalable (digitForm c) := by
  intro y u
  refine ⟨_, scale_entry c y u, fun j => ?_⟩
  rcases coeffScale_cases (P := P) u j with h|⟨i,h⟩
  · exact .inl (by rw [h, one_mul])
  · exact .inr ⟨i, by rw [h]⟩

variable {K : Type} [Field K] [NumberField K] {s p : ℕ} [NeZero s] [Fact p.Prime]

@[expose] public def value {R : Type} [CommRing R] (z : σ → R) :=
  eval₂Hom (Int.castRingHom R) z

omit [NumberField K] in
private theorem commutes {R : Type} [CommRing R] (φ : 𝓞 K →+* R)
    (z : σ → 𝓞 K) (y : σ → ℤ) (he : ∀ j, (y j : R) = φ (z j)) (G : MvPolynomial σ ℤ) :
    (eval y G : R) = φ (value z G) := by
  rw [value, map_eval₂Hom, show φ.comp (Int.castRingHom (𝓞 K)) = Int.castRingHom R from
    Subsingleton.elim .., ← funext he]
  change (Int.castRingHom R) (eval₂Hom (RingHom.id ℤ) y G) = _
  rw [map_eval₂Hom]
  rfl

omit [NumberField K] in
private theorem lift (φ : 𝓞 K →+* W p s (ZMod p)) (z : σ → 𝓞 K)
    {F : Form σ E} (scale : Scalable F)
    (sum : value z (F.a 0) + value z (F.a 1) = value z (F.a 2))
    (unit : ∀ i, IsUnit (φ (value z (F.a i)))) :
    ∃ y : σ → ℤ, (∀ j, (y j : W p s (ZMod p)) = φ (z j)) ∧
      IsLabel F y ∧ ∀ i, (eval y (F.a i) : ZMod p) ≠ 0 := by
  choose b hb using fun j => cast_surjective p s (φ (z j))
  let A i := eval b (F.a i)
  have hA (i) : (A i : W p s (ZMod p)) = φ (value z (F.a i)) := commutes φ z b hb _
  obtain ⟨w, hw⟩ := (unit 0).exists_left_inv
  obtain ⟨a, ha⟩ := cast_surjective p s w
  change (a : W p s (ZMod p)) = w at ha
  let u : Fin 3 → ℤ := ![a * (A 2 - A 1), a * A 0, a * A 0]
  have hu (i) : (u i : W p s (ZMod p)) = 1 := by
    have eq : value z (F.a 2) - value z (F.a 1) = value z (F.a 0) := by rw [← sum, add_sub_cancel_right]
    fin_cases i <;> simp [u, Int.cast_mul, Int.cast_sub, hA, ha, ← map_sub, eq, hw]
  obtain ⟨y, hy, same⟩ := scale b u
  have he (j) : (y j : W p s (ZMod p)) = φ (z j) := by
    rcases same j with h|⟨i,h⟩
    · rw [h]; exact hb j
    · rw [h, Int.cast_mul, hu, one_mul]; exact hb j
  have nonzero (i) : (eval y (F.a i) : ZMod p) ≠ 0 := by
    have h := commutes φ z y he (F.a i)
    have h' := (W.isUnit_iff _).mp (show IsUnit (eval y (F.a i) : W p s (ZMod p)) by rw [h]; exact unit i)
    rw [map_intCast] at h'
    exact h'.ne_zero
  refine ⟨y, he, ⟨?_, fun i h => nonzero i (by rw [h, Int.cast_zero])⟩, nonzero⟩
  rw [hy, hy, hy]
  change a * (A 2 - A 1) * A 0 + a * A 0 * A 1 = a * A 0 * A 2
  ring

variable [Fintype σ] [DecidableEq σ]

/-- Integer polynomials in the center coordinates giving the Taylor matrices. -/
@[expose] public def entryPoly (F : Form σ E) (ε : ℝ) (T J : ℕ) (a : Fin 3)
    (r : F.Row ε T J) (c : Mon σ J) : MvPolynomial σ ℤ :=
  if r.1 = a then hasse c.val (F.h ε T J a * monomial r.2.val 1) else 0

@[expose] public def probe (F : Form σ E) (ε : ℝ) (T J : ℕ) (z : σ → 𝓞 K) (a : Fin 3) :
    Matrix (F.Row ε T J) (Mon σ J) (𝓞 K) :=
  Matrix.of fun r c => value z (entryPoly F ε T J a r c)

omit [NumberField K] [Fintype σ] [DecidableEq σ] in
private theorem sameProbe (F : Form σ E) (ε : ℝ) (T J : ℕ)
    (φ : 𝓞 K →+* W p s (ZMod p)) (z : σ → 𝓞 K) (y : σ → ℤ)
    (he : ∀ j, (y j : W p s (ZMod p)) = φ (z j)) (a : Fin 3) :
    (F.S ε T J y a).map (Int.cast : ℤ → ZMod p) =
      (probe F ε T J z a).map (W.base.comp φ) := by
  ext r c
  have h := congrArg W.base (commutes φ z y he (entryPoly F ε T J a r c))
  rw [map_intCast] at h
  simp only [Matrix.map_apply, probe, Matrix.of_apply, RingHom.comp_apply]
  refine Eq.trans ?_ h
  simp only [Form.S_apply, entryPoly, coeff_translate]
  split <;> simp

/-- Every finite family with exact sums and nonzero entries works. There is
    no hypothesis about the distribution of split primes or size of lifts. -/
public theorem certificates (P : Param) {ι : Type} [Finite ι] (F : Form σ P.E)
    (scale : Scalable F) (z : ι → σ → 𝓞 K)
    (sum : ∀ i, value (z i) (F.a 0) + value (z i) (F.a 1) = value (z i) (F.a 2))
    (nz : ∀ i a, value (z i) (F.a a) ≠ 0)
    (T : ℕ) (hT : P.s ^ 6 + 2 ≤ T) (haxis : Fintype.card σ ≤ T) [NeZero P.s] :
    ∃ᶠ l : ℕ in atTop, ∃ (_ : Fact l.Prime) (red : 𝓞 K →+* W l P.s (ZMod l)),
      ∀ target, HasCert (fun i x => red (z i x))
        (fun i a => (probe F P.eps T (P.J T) (z i) a).map (W.base.comp red)) 0 target
        ((P.s : ℝ)^2 * (T * (l : ℝ) ^ (P.s-1))) (P.rho * (T * (l : ℝ) ^ (P.s-1))) := by
  have units := eventually_all.mpr fun i => eventually_all.mpr fun a =>
    eventually_witt_isUnit (nz i a) P.s
  have mc := movingCertificates (ι := ι) P F T hT haxis
  refine ((frequently_witt (𝓞 K) P.s).and_eventually (mc.and units)).mono ?_
  rintro l ⟨⟨inst, ⟨red⟩⟩, main, hu⟩
  choose y he hy hn using fun i => lift red (z i) scale (sum i) (fun a => hu i a red)
  refine ⟨inst, red, fun target => ?_⟩
  have got := main y hy hn target
  have hvec : (fun i j => (y i j : W l P.s (ZMod l))) = fun i j => red (z i j) :=
    funext fun i => funext (he i)
  rw [hvec] at got
  simp_rw [fun i => sameProbe F P.eps T (P.J T) red (z i) (y i) (he i)] at got
  exact got

#print axioms certificates
end
end OAI.NumberTheory.Lucas
