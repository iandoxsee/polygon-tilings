import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.HeightInequality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Arity-two specialization. The hypothesis is the actual upstream definition. -/

open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Unbounded
open NumberField IsDedekindDomain
noncomputable section
namespace Granville

variable {F : Type} [Field F] [NumberField F]

def ht (x : F) := Height.logHeight₁ x / (Module.finrank ℚ F : ℝ)

open Classical in
def rad (x : F) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 F),
    if v.valuation F x = 1 ∧ v.valuation F (1-x) = 1
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ F

lemma triple_rad (x : F) : radical ![x,1-x,-1] = rad x := by
  classical
  unfold radical rad
  apply finsum_congr
  intro v
  have hv : v.valuation F (-1) = 1 := by simp
  have eq : (∀ i j : Fin 3, v.valuation F (![x,1-x,-1] i) =
      v.valuation F (![x,1-x,-1] j)) ↔
      v.valuation F x = 1 ∧ v.valuation F (1-x) = 1 := by
    constructor
    · intro h
      exact ⟨(h 0 2).trans hv, (h 1 2).trans hv⟩
    · rintro ⟨h₁,h₂⟩
      have ha (i : Fin 3) : v.valuation F (![x,1-x,-1] i) = 1 := by
        fin_cases i
        · exact h₁
        · exact h₂
        · exact hv
      exact fun i j => (ha i).trans (ha j).symm
  simp only [eq]

lemma triple_ht (x : F) : ht x ≤ tupleHeight ![x,1-x,-1] := by
  unfold ht tupleHeight
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := Height.logHeight_comp_le (![0,2] : Fin 2 → Fin 3) ![x,1-x,-1]
  have he : (![x,1-x,-1] ∘ (![0,2] : Fin 2 → Fin 3)) = ![x,-1] := by
    funext i
    fin_cases i <;> rfl
  rw [he, ← Height.logHeight₁_div_eq_logHeight, div_neg, div_one, Height.logHeight₁_neg] at h
  exact h

lemma self_charge (F : Type) [Field F] [NumberField F] : charge F F = 0 := by
  have e (w : HeightOneSpectrum (𝓞 F)) : w.asIdeal.ramificationIdx (𝓞 F) = 1 :=
    Ideal.ramificationIdx_eq_one _ _
  unfold charge
  apply div_eq_zero_iff.mpr
  left
  apply finsum_eq_zero_of_forall_eq_zero
  intro w
  change ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm = 0
  rw [e w, Nat.cast_one, sub_self, zero_mul]

lemma cost_nonneg (u : ℝ) (F : Type) [Field F] [NumberField F] : 0 ≤ cost u F := by
  have d : 0 ≤ normalizedLogDiscriminant F := div_nonneg (Real.log_nonneg
    (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))) (by positivity)
  unfold cost
  positivity

theorem relative (input : SharpHigherAbc) {ε u : ℝ} (he : 0 < ε) (hu : 0 < u)
    {b : ℕ} (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
      [Algebra K E], Module.finrank K E ≤ b → ∀ x : E, x ≠ 0 → x ≠ 1 →
        ht x ≤ (1 + ε) * (rad x + charge K E) + C * cost u K := by
  obtain ⟨P,_,_,one,H⟩ := input 2 (by decide) ε he b hb
  obtain ⟨C,H⟩ := H u hu
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro K E _ _ _ _ _ hd x h0 h1
  let a : Fin (2+1) → E := ![x,1-x,-1]
  have hs : ∑ i, a i = 0 := by simp [a, Fin.sum_univ_succ]; ring
  have hn (i) : a i ≠ 0 := by
    fin_cases i
    · exact h0
    · exact sub_ne_zero.mpr (Ne.symm h1)
    · exact neg_ne_zero.mpr one_ne_zero
  have hr : Module.finrank K (ratioField K a) ≤ b :=
    (Module.finrank_bot_le_finrank_of_isScalarTower K (ratioField K a) E).trans hd
  have H' := H K E a hs hn (by rw [one rfl, map_one]; exact one_ne_zero) hr
  rw [show radical a = rad x from triple_rad x] at H'
  exact (triple_ht x).trans (H'.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (cost_nonneg u K)) _))

theorem uniform (input : SharpHigherAbc) {ε u : ℝ} (he : 0 < ε) (hu : 0 < u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
      ht x ≤ (1 + ε) * rad x + C * cost u F := by
  obtain ⟨C,hC,H⟩ := relative input he hu (b := 1) le_rfl
  refine ⟨C,hC,?_⟩
  intro F _ _ x h0 h1
  simpa only [self_charge, add_zero] using H F F (by simp) x h0 h1

lemma ht_pow (x : F) (k : ℕ) : ht (x^k) = k * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

lemma ht_twist (g ζ : F) {m : ℕ} (hm : 0 < m) (hz : ζ^m = 1) (k : ℕ) :
    ht (g^k/ζ) = k * ht g := by
  apply mul_left_cancel₀ (show (m : ℝ) ≠ 0 by positivity)
  rw [← ht_pow, div_pow, hz, div_one, ht_pow, ht_pow]

lemma ht_sub (x : F) : ht (1-x) ≤ ht x + Real.log 2 := by
  have h := Height.logHeight₁_sub_le (1 : F) x
  rw [NumberField.totalWeight_eq_finrank, Height.logHeight₁_one, add_zero] at h
  have hp : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold ht
  rw [add_comm, ← mul_div_cancel_left₀ (Real.log 2) hp.ne', ← add_div]
  exact div_le_div_of_nonneg_right h hp.le

#print axioms uniform
#print axioms ht_twist
#print axioms ht_sub
end Granville

