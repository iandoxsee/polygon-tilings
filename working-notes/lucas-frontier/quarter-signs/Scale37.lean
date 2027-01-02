import Cut37.Height27
import Tower37

noncomputable section
namespace Granville.Scale37
open Real LucasContact Tower37

/-- Direct index cutoff for an odd primitive prime of valuation exactly one. -/
theorem exactTail {P Q : ℤ} (hp : Admissible P Q) {n : ℕ}
    (hn : cutoff (bits 320 215) 100 70 ≤ n) : NewPrime P Q n := by
  have h := Nat.ceil_le.mp hn
  exact Height27.logTail hp rfl ((le_log_iff_exp_le ((exp_pos _).trans_le h)).mpr h)

/-- A round bound independent of both coefficients and the factorization of n. -/
theorem uniform {P Q : ℤ} (hp : Admissible P Q) {n : ℕ}
    (hn : tower 68805 ≤ n) : NewPrime P Q n :=
  exactTail hp (newUpper.trans hn)

private lemma baseFloor : exp (exp 68804) ≤ (bits 320 215:ℝ)^100 := by
  have h : exp 68800 ≤ log (bits 320 215) := by
    apply le_trans _ (bitBounds 320 215).1
    have a := pow_le_pow_left₀ (exp_pos 320).le (Nat.le_ceil (exp 320)) 215
    rw [← exp_nat_mul] at a
    norm_num at a
    exact a
  have four : exp 4 ≤ 100 := by
    have a := pow_le_pow_left₀ (exp_pos 1).le (show exp 1 ≤ 2.75 by linarith [exp_one_lt_d9]) 4
    rw [← exp_nat_mul] at a
    norm_num at a
    linarith
  rw [← le_log_iff_exp_le (by unfold bits; positivity), log_pow, Nat.cast_ofNat,
    show (68804:ℝ) = 4 + 68800 by norm_num, exp_add]
  exact mul_le_mul four h (exp_pos _).le (by norm_num)

theorem newLower : tower 68804 ≤ cutoff (bits 320 215) 100 70 := by
  apply Nat.ceil_mono
  apply exp_le_exp.mpr
  exact baseFloor.trans (by
    linarith only [pow_nonneg (Nat.cast_nonneg (α := ℝ) (bits 320 215)) 100,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) (bits 320 215)) 70])

/-- A limitation of this parameter interface, independent of any index. -/
theorem heightFloor (p : OAI.NumberTheory.Lucas.Setup) :
    exp (exp (exp 68804)) ≤ p.H := by
  apply (le_log_iff_exp_le p.H_pos).mp
  apply le_trans _ (PriceReview.unavoidable p).2.2
  change _ ≤ 1000 * (bits 320 215:ℝ)^100
  exact baseFloor.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

#print axioms newLower
#print axioms heightFloor
#print axioms exactTail
#print axioms uniform
#print axioms Height27.oddTail
#print axioms PriceReview.setup_iff
#print axioms OAI.NumberTheory.ABC.Count.auxBound

end Granville.Scale37
