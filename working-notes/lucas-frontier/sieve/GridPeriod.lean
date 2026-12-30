import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Both endpoints of the threshold count and the exact period reduction.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.GridPeriod
open Finset
variable {a m p q X Y : ℕ}

theorem lower (dq : q ∣ m) (eq : X ≡ Y [MOD 2*a*q]) (i : ℕ) :
    i*(m/q)*X/(2*a) ≡ i*(m/q)*Y/(2*a) [MOD m] := by
  have e := (eq.mul_left' (m/q)).mul_left i
  rw [show m/q*(2*a*q)=2*a*m by rw [mul_left_comm,Nat.div_mul_cancel dq],
    ← mul_assoc i,← mul_assoc i] at e
  unfold Nat.ModEq at *
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self _ (2*a) m]
  exact congrArg (fun x => x/(2*a)) e

theorem lowerOriginal (eq : X ≡ Y [MOD 2*a*q]) (i : ℕ) :
    i*(m*X)/(2*a*q) ≡ i*(m*Y)/(2*a*q) [MOD m] := by
  have e := (eq.mul_left' m).mul_left i
  unfold Nat.ModEq at *
  rw [← Nat.mod_mul_left_div_self, ← Nat.mod_mul_left_div_self _ (2*a*q) m]
  exact congrArg (fun x => x/(2*a*q)) e

theorem upper (hm : 0<m) (hx : Odd X) (t : ℕ) :
    (t*(m*X)/2)%m = if t%2=0 then 0 else m/2 := by
  let n := t*X
  have hp : n%2=t%2 := by
    unfold n
    rw [Nat.mul_mod,Nat.odd_iff.mp hx,mul_one,Nat.mod_mod]
  have he : t*(m*X) = m*(t%2)+2*(m*(n/2)) := by
    rw [← hp, mul_left_comm 2 m,← mul_add,Nat.mod_add_div]
    unfold n
    ring
  rw [he,Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_mod_self_left]
  split_ifs with h
  · simp [h]
  · rw [show t%2=1 by omega,mul_one,Nat.mod_eq_of_lt (by omega : m/2<m)]

theorem upperPower (hm : 0<m) (hp : Odd p) (t b : ℕ) :
    (t*(m*p^(b+1)/p)/2)%m = if t%2=0 then 0 else m/2 := by
  rw [pow_succ,← mul_assoc,Nat.mul_div_cancel _ hp.pos]
  exact upper hm hp.pow t

variable {K : Type*} [AddCommGroup K]
def countTo (f : ℕ → K) (k : ℕ) := ∑ j ∈ range k, f (j+1)

theorem countReduce (hm : 0<m) (f : ℕ → K) (per : ∀ j, f (m+j) = f j)
    (zero : countTo f m = 0) (n : ℕ) : countTo f n = countTo f (n%m) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n<m
    · rw [Nat.mod_eq_of_lt h]
    have step (d : ℕ) : countTo f (m+d) = countTo f d := by
      unfold countTo
      rw [sum_range_add,show (∑ j ∈ range m, f (j+1)) = 0 from zero,zero_add]
      simp only [add_assoc,per]
    have e := step (n-m)
    rw [Nat.add_sub_of_le (by omega)] at e
    rw [e, ih (n-m) (by omega), ← Nat.mod_eq_sub_mod (by omega : n≥m)]

theorem countInterval (f : ℕ → K) (x y : ℕ) (le : x≤y) :
    (∑ j ∈ Ico (x+1) (y+1), f j) = countTo f y - countTo f x := by
  have e (k : ℕ) : countTo f k = ∑ j ∈ Ico 1 (k+1), f j := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel]
    simp only [countTo,add_comm 1]
  rw [e,e,sum_Ico_eq_sub _ (by omega),sum_Ico_eq_sub _ (by omega),sum_Ico_eq_sub _ (by omega)]
  abel

theorem thresholdPeriod (hm : 0<m) (f : ℕ → K) (per : ∀ j, f (m+j) = f j)
    (zero : countTo f m = 0) (hp : Odd p) (t i b c : ℕ)
    (eq : p^(b+1) ≡ p^(c+1) [MOD 2*a*q])
    (lb : i*(m*p^(b+1))/(2*a*q) ≤ t*(m*p^(b+1)/p)/2)
    (lc : i*(m*p^(c+1))/(2*a*q) ≤ t*(m*p^(c+1)/p)/2) :
    (∑ j ∈ Ico (i*(m*p^(b+1))/(2*a*q)+1) (t*(m*p^(b+1)/p)/2+1), f j) =
    (∑ j ∈ Ico (i*(m*p^(c+1))/(2*a*q)+1) (t*(m*p^(c+1)/p)/2+1), f j) := by
  rw [countInterval _ _ _ lb, countInterval _ _ _ lc]
  have hw : i*(m*p^(b+1))/(2*a*q)%m = i*(m*p^(c+1))/(2*a*q)%m := lowerOriginal eq i
  have hr := countReduce hm f per zero
  rw [hr (t*(m*p^(b+1)/p)/2),hr (t*(m*p^(c+1)/p)/2),upperPower hm hp,upperPower hm hp,
    hr (i*(m*p^(b+1))/(2*a*q)),hr (i*(m*p^(c+1))/(2*a*q)),hw]

end FirstPrimes.GridPeriod
