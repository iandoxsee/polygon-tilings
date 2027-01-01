import LocalDimension

namespace Granville.DyadicLift

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- A square root with residue one and its Frobenius translate give
the forced branch modulo four. No connectedness of the residue ring
is used. Here w = sigma v, z = sigma a and w = v^2 + 2e. -/
theorem forcedBranch (a z v w e : R)
    (h : (1+2*v)^2 = 1+4*a) (h' : (1+2*w)^2 = 1+4*z)
    (frob : w = v^2+2*e) :
    let b := (1+2*v)*(1+2*w)
    b^2 = (1+4*a)*(1+4*z) ∧ b = 1+2*a+4*(e+v*w) := by
  dsimp only
  constructor
  · rw [mul_pow,h,h']
  have ha : a = v+v^2 := by
    apply mul_left_cancel₀ (by norm_num : (4:R) ≠ 0)
    linear_combination -h
  rw [ha,frob]
  ring

/-- Comparing two roots in the same branch costs just one binary digit. -/
theorem sameBranch (x y c : R) (M : ℕ)
    (s : x+y = 2*(1+2*c)) (h : (2:R)^(M+1) ∣ x^2-y^2) :
    (2:R)^M ∣ x-y := by
  rw [sq_sub_sq,s,pow_succ',mul_assoc] at h
  have H := (mul_dvd_mul_iff_left (by norm_num : (2:R) ≠ 0)).mp h
  clear h
  induction M with
  | zero => simp
  | succ k ih =>
    have prev := ih (dvd_trans (pow_dvd_pow _ (Nat.le_succ k)) H)
    have d : (2:R)^(k+1) ∣ 2*(c*(x-y)) := by
      rw [pow_succ']
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right prev _)
    apply dvd_sub H d |>.trans ?_
    ring_nf
    exact dvd_refl _

/-- Exact lifting once Fourier coefficients lie inside the residue interval. -/
theorem coeffZero {a : ℤ} {M : ℕ}
    (small : |a| < 2^M) (div : (2:ℤ)^M ∣ a) : a = 0 := by
  by_contra h
  have da : (2:ℤ)^M ∣ |a| := by
    rcases le_total 0 a with ha|ha
    · rwa [abs_of_nonneg ha]
    · rw [abs_of_nonpos ha]
      exact dvd_neg.mpr div
  exact small.not_ge (Int.le_of_dvd (abs_pos.mpr h) da)

#print axioms forcedBranch
#print axioms sameBranch
#print axioms coeffZero
end Granville.DyadicLift

