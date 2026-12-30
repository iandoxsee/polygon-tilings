import Mathlib.Tactic.Ring

namespace FirstPrimes.LiftPrecision

-- The lower fold gives two orientations. The congruence on the
-- larger prime and the nonzero orientation residue rule one out.
theorem lift (K R V q d m : ℤ) (positive : 2 ≤ V) (hq : 1 ≤ q)
    (size : m ≤ q*V)
    (measured : 3*q*(K-R) < m+3*q ∧ 3*q*(R-K) < m+3*q)
    (orient : V ∣ K-R ∨ V ∣ K+R+1)
    (keep : q ∣ K-R) (lower : q ∣ V)
    (ref : ¬q ∣ d*(2*R+1)) : K = R := by
  have same : V ∣ K-R := by
    rcases orient with h | h
    · exact h
    · exfalso
      apply ref
      apply dvd_mul_of_dvd_right
      have e := Int.dvd_sub (dvd_trans lower h) keep
      rwa [show K+R+1-(K-R) = 2*R+1 by ring] at e
  have close (a : ℤ) (h : 3*q*a < m+3*q) : a < V := by
    by_contra ha
    have h1 := Int.mul_le_mul_of_nonneg_left (show V ≤ a by omega) (show 0 ≤ 3*q by omega)
    have h2 := Int.mul_le_mul_of_nonneg_left positive (show 0 ≤ q by omega)
    rw [show 3*q*V = 3*(q*V) by ring] at h1
    omega
  have h := close _ measured.1
  have g := close _ measured.2
  rcases lt_trichotomy K R with a | a | a
  · have d' : V ∣ R-K := by rw [← neg_sub]; exact Int.dvd_neg.mpr same
    have := Int.le_of_dvd (show 0 < R-K by omega) d'
    omega
  · exact a
  · have := Int.le_of_dvd (show 0 < K-R by omega) same
    omega

#print axioms lift
end FirstPrimes.LiftPrecision

namespace FirstPrimes.LiftPrecision

-- A third or sixth never lies halfway between consecutive integers
-- at the levels under consideration.
theorem reference (m q d : ℤ) (hq : 4 < q) (hm : q ∣ m)
    (hd : d = 3 ∨ d = 6) (unit : m%6 = 1 ∨ m%6 = 5) :
    ¬q ∣ d*(2*(m/d)+1) := by
  have small : -q < d - 2*(m%d) ∧ d - 2*(m%d) < q ∧ d - 2*(m%d) ≠ 0 := by
    rcases hd with rfl | rfl <;> omega
  intro h
  have hdiff := Int.dvd_sub h (dvd_mul_of_dvd_right hm 2)
  have eq : d*(2*(m/d)+1)-2*m = d-2*(m%d) := by
    have div := Int.emod_add_mul_ediv m d
    calc
      _ = 2*(m%d+d*(m/d))+d-2*(m%d)-2*m := by ring
      _ = _ := by rw [div]; ring
  rw [eq] at hdiff
  rcases lt_or_gt_of_ne small.2.2 with hneg | hpos
  · have := Int.le_of_dvd (show 0 < -(d-2*(m%d)) by omega) (Int.dvd_neg.mpr hdiff)
    omega
  · have := Int.le_of_dvd hpos hdiff
    omega

#print axioms reference
end FirstPrimes.LiftPrecision
