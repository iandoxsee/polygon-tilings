import CollapseHeight
noncomputable section
namespace Granville
open LayerPrimitive Finset Real OAI.NumberTheory.Lucas
variable {P Q : ℤ} {n b : ℕ}

/-- Conditional on the local and height obstructions. -/
theorem branchOverlap (L : Finset ℕ) (D : ℕ) (C : ℝ)
    (pr : ∀ l ∈ L, Nat.Prime l) (pos : 0 < D)
    (localTest : ¬HasWitness P Q n → ∀ l ∈ L, l ∣ D)
    (height : ¬HasWitness P Q n → log D ≤ C + 7 * log |(Q:ℝ)|)
    (big : C + 7 * log |(Q:ℝ)| < log ((∏ l ∈ L, l : ℕ):ℝ)) :
    HasWitness P Q n := by
  by_contra bad
  have dvd := collapseProduct L D pr (localTest bad)
  have lp : 0 < ∏ l ∈ L, l := Finset.prod_pos (fun l h => (pr l h).pos)
  have le := log_le_log (Nat.cast_pos.mpr lp : (0:ℝ) < ↑(∏ l ∈ L, l))
    (Nat.cast_le.mpr (Nat.le_of_dvd pos dvd))
  exact (not_lt_of_ge (le.trans (height bad))) big

/-- The earlier effective coefficient bound removes Q from the numerical test. -/
theorem branchUniform (hp : Admissible P Q)
    (eb : b = digits (2^5800)) (low : lowerIndex b ≤ n)
    (L : Finset ℕ) (D : ℕ) (C : ℝ)
    (pr : ∀ l ∈ L, Nat.Prime l) (pos : 0 < D)
    (localTest : ¬HasWitness P Q n → ∀ l ∈ L, l ∣ D)
    (height : ¬HasWitness P Q n → log D ≤ C + 7 * log |(Q:ℝ)|)
    (big : C + 14 * heightCap b n < log ((∏ l ∈ L, l : ℕ):ℝ)) :
    HasWitness P Q n := by
  by_contra bad
  have upper := (exceptionWindow hp eb low (fun h => bad (newOdd h))).2.2
  have q0 : (Q:ℝ) ≠ 0 := by exact_mod_cast hp.2.1
  have q := log_le_log (abs_pos.mpr q0) upper
  rw [log_pow,log_exp] at q
  norm_num at q
  exact bad (branchOverlap L D C pr pos localTest height (by rw [log_abs]; linarith))

theorem branchLog {X Y A Z : ℝ} (x : 1 ≤ X) (y : 1 ≤ Y) (z : 0 < Z)
    (bound : Z ≤ Y*X*(X^2+4*Y)) (a : 0 ≤ A)
    (h : log X ≤ A + 2*log Y) :
    log Z ≤ log 5 + 3*A + 7*log Y := by
  have ly := log_nonneg y
  have yp : 0<Y := by linarith
  have xp : 0<X := by linarith
  have b : X^2+4*Y ≤ 5*exp (2*A + 4*log Y) := by
    have u : X^2 ≤ exp (2*A + 4*log Y) := by
      rw [←log_le_iff_le_exp (by positivity),log_pow]; push_cast; linarith
    have v : Y ≤ exp (2*A + 4*log Y) := by
      rw [←log_le_iff_le_exp yp]; linarith
    linarith
  have le := log_le_log z (bound.trans
    (mul_le_mul_of_nonneg_left b (show 0 ≤ Y*X by positivity)))
  rw [log_mul (by positivity) (by positivity),log_mul yp.ne' xp.ne',
      log_mul (by norm_num) (by positivity),log_exp] at le
  linarith

#print axioms branchOverlap
#print axioms branchUniform
#print axioms branchLog
end Granville
