import BranchOverlap
noncomputable section
namespace Granville
open LayerPrimitive Real OAI.NumberTheory.Lucas

/-- At a failure the number of required binary digits can be bounded
    from the index alone. This is a bound on 4 log₂(2 H^t). -/
theorem windowDigits {P Q : ℤ} {n b t : ℕ}
    (hp : Admissible P Q) (eb : b = digits (2^5800)) (low : lowerIndex b ≤ n)
    (bad : ¬HasWitness P Q n) :
    4 * log (2 * (4 * ((P:ℝ)^2 + 4*|(Q:ℝ)|))^t) ≤
      (4 + t * (20 + 12 * heightCap b n)) * log 2 := by
  obtain ⟨_,p,q⟩ := exceptionWindow hp eb low (fun h => bad (newOdd h))
  have q0 : (Q:ℝ) ≠ 0 := by exact_mod_cast hp.2.1
  have ph := pow_le_pow_left₀ (abs_nonneg _) p 2
  rw [sq_abs] at ph
  have z : 0 < 4 * ((P:ℝ)^2 + 4*|(Q:ℝ)|) := by positivity
  have h := log_le_log z
    (show 4 * ((P:ℝ)^2 + 4*|(Q:ℝ)|) ≤ 2^5 * exp (heightCap b n)^2 by
      linarith only [ph,q])
  rw [log_mul (by norm_num : (2:ℝ)^5 ≠ 0) (by positivity), log_pow, log_pow, log_exp] at h
  rw [log_mul (by norm_num) (by positivity), log_pow]
  norm_num at h ⊢
  have u : 0 < heightCap b n := exp_pos _
  have v : 4 * log (4 * ((P:ℝ)^2 + 4*|(Q:ℝ)|)) ≤
      (20 + 12 * heightCap b n) * log 2 := by
    linarith only [h,u,mul_le_mul_of_nonneg_left log_two_gt_d9.le u.le]
  linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg t)]

/-- Conditional on the arithmetic dyadic obstruction. -/
theorem dyadicWindow {P Q : ℤ} {n b t M : ℕ}
    (hp : Admissible P Q) (eb : b = digits (2^5800)) (low : lowerIndex b ≤ n)
    (enough : 4 + (t:ℝ) * (20 + 12 * heightCap b n) ≤ M)
    (obstruction : ¬HasWitness P Q n →
      M * log (2:ℝ) < 4 * log (2 * (4 * ((P:ℝ)^2 + 4*|(Q:ℝ)|))^t)) :
    HasWitness P Q n := by
  by_contra bad
  exact (obstruction bad).not_ge ((windowDigits hp eb low bad).trans
    (mul_le_mul_of_nonneg_right enough (log_nonneg (by norm_num))))

#print axioms windowDigits
#print axioms dyadicWindow
end Granville
