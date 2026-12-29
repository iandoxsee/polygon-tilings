import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A coefficient recurrence for f^q = F^p. The Euler derivation avoids
division by the variable and works directly on formal power series. -/
namespace FirstPrimes.Normal
open PowerSeries Finset
noncomputable section

abbrev Series := PowerSeries ℚ
abbrev Integral := PowerSeries ℤ
def liftSeries (F : Integral) : Series := PowerSeries.map (Int.castRingHom ℚ) F
theorem lift_coeff (F : Integral) (i : ℕ) :
    coeff i (liftSeries F) = ((coeff i F : ℤ) : ℚ) := coeff_map _ _ _

def theta (f : Series) : Series := PowerSeries.mk (fun n => (n:ℚ)*coeff n f)

theorem theta_coeff (f : Series) (n : ℕ) : coeff n (theta f) = (n:ℚ)*coeff n f :=
  coeff_mk _ _

theorem theta_mul (f g : Series) : theta (f*g) = theta f * g + f * theta g := by
  ext n
  rw [theta_coeff,map_add,coeff_mul,coeff_mul,coeff_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro ij hij
  rw [mem_antidiagonal] at hij
  rw [theta_coeff,theta_coeff,← hij,Nat.cast_add]
  ring

theorem theta_pow (f : Series) (n : ℕ) :
    theta (f^n) * f = PowerSeries.C (n:ℚ) * f^n * theta f := by
  induction n with
  | zero =>
    have e : theta 1 = 0 := by
      ext i
      rw [theta_coeff,coeff_one,map_zero]
      split <;> simp_all
    simp [e]
  | succ n ih =>
    rw [pow_succ,theta_mul,Nat.cast_add,Nat.cast_one,map_add,map_one,ih]
    ring

/-- Implicit differentiation without dividing by f. -/
theorem relation (F f : Series) (p q : ℕ) (hu : F ≠ 0) (he : f^q=F^p) :
    PowerSeries.C (p:ℚ)*(theta F*f) = PowerSeries.C (q:ℚ)*(F*theta f) := by
  apply mul_left_cancel₀ (pow_ne_zero p hu)
  calc
    _ = theta (F^p)*F*f := by rw [theta_pow];ring
    _ = theta (f^q)*f*F := by rw [he];ring
    _ = _ := by rw [theta_pow,he];ring

def weight (F : Integral) (p q n i : ℕ) : ℤ :=
  ((p:ℤ)*i-(q:ℤ)*((n-i:ℕ):ℤ))*coeff i F

theorem balance (F : Integral) (f : Series) (p q n : ℕ)
    (hu : coeff 0 F = 1) (he : f^q=(liftSeries F)^p) :
    (∑ i ∈ range (n+1), (weight F p q n i : ℚ) * coeff (n-i) f) = 0 := by
  have nz : liftSeries F ≠ 0 := by
    intro z
    have u := lift_coeff F 0
    rw [z,map_zero,hu,Int.cast_one] at u
    exact zero_ne_one u
  have h := congrArg (coeff n) (relation _ _ p q nz he)
  rw [coeff_C_mul,coeff_C_mul,coeff_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (theta (liftSeries F))*coeff j f),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (liftSeries F)*coeff j (theta f))] at h
  replace h := sub_eq_zero.mpr h
  rw [mul_sum,mul_sum,← sum_sub_distrib] at h
  rw [← h]
  apply sum_congr rfl
  intro i _
  rw [theta_coeff,theta_coeff,lift_coeff,weight]
  push_cast
  ring

theorem recurrence (F : Integral) (f : Series) (p q n : ℕ)
    (hu : coeff 0 F = 1) (he : f^q=(liftSeries F)^p) :
    (q:ℚ)*((n:ℚ)+1)*coeff (n+1) f =
    ∑ j ∈ range (n+1), (weight F p q (n+1) (j+1) : ℚ) * coeff (n-j) f := by
  have h := balance F f p q (n+1) hu he
  rw [sum_range_succ'] at h
  have z : (weight F p q (n+1) 0:ℚ) = -((q:ℚ)*((n:ℚ)+1)) := by
    simp [weight,hu]
  simp only [z,Nat.sub_zero,Nat.succ_sub_succ,neg_mul,← sub_eq_add_neg] at h
  exact (sub_eq_zero.mp h).symm

end
end FirstPrimes.Normal
#print axioms FirstPrimes.Normal.relation
#print axioms FirstPrimes.Normal.recurrence
