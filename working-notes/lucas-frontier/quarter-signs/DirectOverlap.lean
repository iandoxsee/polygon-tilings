import CollapseHeight
noncomputable section
namespace Granville
open LayerPrimitive Real Finset OAI.NumberTheory.Lucas
variable {P Q : ℤ} {n b : ℕ}

/-- Direct intersection with the global effective window given the
    divisor obstruction for the chosen set. -/
theorem directOverlap (hp : Admissible P Q)
    (eb : b = digits (2^5800)) (low : lowerIndex b ≤ n)
    (L : Finset ℕ) (D : ℕ) (pr : ∀ l ∈ L, Nat.Prime l) (pos : 0 < D)
    (size : (D:ℝ) ≤ |(Q:ℝ)| * |(P:ℝ)| * (|(P:ℝ)|^2 + 4*|(Q:ℝ)|))
    (localTest : ¬HasWitness P Q n → ∀ l ∈ L, l ∣ D)
    (big : log 16 + 5 * heightCap b n < log ((∏ l ∈ L, l : ℕ):ℝ)) :
    HasWitness P Q n := by
  by_contra bad
  obtain ⟨_,p,q⟩ := exceptionWindow hp eb low (fun h => bad (newOdd h))
  have dv := collapseProduct L D pr (localTest bad)
  have lp : 0 < ∏ l ∈ L, l := prod_pos (fun l h => (pr l h).pos)
  have step : ((∏ l ∈ L, l : ℕ):ℝ) ≤ 16 * exp (5 * heightCap b n) := by
    apply le_trans (Nat.cast_le.mpr (Nat.le_of_dvd pos dv)) (size.trans ?_)
    let a := exp (heightCap b n)
    calc
      _ ≤ a^2 * (2*a) * ((2*a)^2 + 4*a^2) := by
        have pa : 0 ≤ a := (exp_pos _).le
        gcongr
      _ = 16 * exp (5 * heightCap b n) := by
        rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.exp_nat_mul]
        unfold a
        ring
  have small := log_le_log (Nat.cast_pos.mpr lp) step
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at small
  exact big.not_ge small

#print axioms directOverlap
end Granville
