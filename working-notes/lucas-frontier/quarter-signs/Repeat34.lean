import Budget33
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Granville.Repeat34
open Real

/-- Convert the discrepancy of one rational row to a bound on log(A/rho).
X is log M, W is total weight, Z is negative mass. -/
theorem row {X W Z r u L a : ℝ} (hr : 12*u ≤ r) (hu : 2 ≤ u)
    (scale : |X-2*r*L| ≤ 2) (total : |X-W| ≤ 2) (lo : W ≤ X)
    (minus : |r*a-Z| ≤ 2) (bias : |2*Z-W| ≤ W/u) :
    u * |a-L| ≤ L+1 := by
  have h : 0 < u := by linarith
  have h' : 0 < r := by linarith
  rw [le_div_iff₀ h] at bias
  have t : |2*Z-W| * u ≤ 2*r*L+2 := by linarith [(abs_le.mp scale).2]
  have j := (le_div_iff₀ h).mpr t
  replace j := abs_le.mp j
  replace scale := abs_le.mp scale
  replace total := abs_le.mp total
  replace minus := abs_le.mp minus
  apply (le_div_iff₀' h).mp
  have k : ((2*r*L+2)/u)*u = 2*r*L+2 := div_mul_cancel₀ _ h.ne'
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < r*u by positivity)
    have b : -((2*r*L+2)/u)-8 ≤ 2*r*(a-L) := by linarith
    have c := mul_le_mul_of_nonneg_right b h.le
    rw [sub_mul,neg_mul,k] at c
    field_simp
    nlinarith
  · apply le_of_mul_le_mul_left _ (show 0 < r*u by positivity)
    have b : 2*r*(a-L) ≤ (2*r*L+2)/u+8 := by linarith
    have c := mul_le_mul_of_nonneg_right b h.le
    rw [add_mul,k] at c
    field_simp
    nlinarith

theorem precision {a x q u : ℝ} (ha : 0 < a) (aq : a ≤ q)
    (hu : 32*q^2+1 ≤ u) (bound : u * |log a - log x| ≤ log x + 1) :
    |log a - log x| * (32*q) ≤ 1 := by
  have hq := ha.trans_le aq
  have h : (u-1)*|log a - log x| ≤ q := by
    linarith [neg_le_abs (log a - log x), log_le_sub_one_of_pos ha]
  apply le_of_mul_le_mul_left _ hq
  nlinarith [mul_le_mul_of_nonneg_right hu (abs_nonneg (log a - log x))]

theorem round {a x q : ℝ} (ha : 0 < a) (hx : 0 < x) (hq : 1 ≤ q) (aq : a ≤ q)
    (near : |log a-log x| * (32*q) ≤ 1) : |a-x| ≤ 1/8 := by
  have m := log_le_sub_one_of_pos (div_pos ha hx)
  have n := log_le_sub_one_of_pos (div_pos hx ha)
  rw [log_div ha.ne' hx.ne'] at m
  rw [log_div hx.ne' ha.ne'] at n
  have m' := (le_div_iff₀ hx).mp (le_sub_iff_add_le.mp m)
  have n' := (le_div_iff₀ ha).mp (le_sub_iff_add_le.mp n)
  set e := |log a - log x|
  have e0 : 0 ≤ e := abs_nonneg _
  have e1 : e ≤ 1/32 := by nlinarith
  have lo : x-a ≤ e*x := by nlinarith [mul_le_mul_of_nonneg_right (neg_le_abs (log a-log x)) hx.le]
  have hi : a-x ≤ e*a := by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (log a-log x)) ha.le]
  have xq : x ≤ 2*q := by nlinarith
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

/-- With equal products, the second log error is exactly the opposite. -/
theorem complementary {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) (prod : a*b=x*y) :
    |log b-log y| = |log a-log x| := by
  have t := congrArg log prod
  rw [log_mul ha.ne' hb.ne',log_mul hx.ne' hy.ne'] at t
  rw [show log b-log y = -(log a-log x) by linarith, abs_neg]

theorem intGap {i j : ℤ} (h : |(i:ℝ)-j| < 1) : i=j := by
  rw [← Int.cast_sub,← Int.cast_abs] at h
  have h' : |i-j| < (1:ℤ) := by exact_mod_cast h
  rw [abs_lt] at h'
  omega

theorem roots {a b P e : ℤ} {x y : ℝ} (sum : x+e*y=P)
    (sign : e=1 ∨ e= -1) (prod : (a:ℝ)*b=x*y) (ord : y < x) (pos : 0 < y)
    (ha : |(a:ℝ)-x| ≤ 1/8) (hb : |(b:ℝ)-y| ≤ 1/8) :
    a+e*b=P ∧ (a:ℝ)=x ∧ (b:ℝ)=y := by
  replace ha := abs_le.mp ha
  replace hb := abs_le.mp hb
  have z : a+e*b=P := by
    apply intGap
    push_cast
    rcases sign with rfl|rfl <;> push_cast at * <;> exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have sz : (a:ℝ)+e*b=P := by exact_mod_cast z
  refine ⟨z, ?_⟩
  rcases sign with rfl|rfl <;> push_cast at *
  · have eq : ((a:ℝ)-x)*((a:ℝ)-y) = 0 := by
      linear_combination (a:ℝ)*sz - (a:ℝ)*sum - prod
    rcases mul_eq_zero.mp eq with l|l
    · constructor <;> linarith
    have t : a=b := intGap (abs_lt.mpr ⟨by linarith,by linarith⟩)
    subst b
    exfalso
    linarith
  · have eq : ((a:ℝ)-x)*((a:ℝ)+y) = 0 := by
      linear_combination (a:ℝ)*sz - (a:ℝ)*sum + prod
    rcases mul_eq_zero.mp eq with l|l
    · constructor <;> linarith
    have t : a= -b := intGap (by push_cast; exact abs_lt.mpr ⟨by linarith,by linarith⟩)
    subst a
    push_cast at *
    exfalso
    linarith

lemma toAbs {a b : ℤ} (h : a ∣ b) : a ∣ |b| := by
  rcases le_total 0 b with g|g
  · rwa [abs_of_nonneg g]
  · rw [abs_of_nonpos g]
    exact dvd_neg.mpr h

theorem tail {err den lead m : ℤ} (dv : m ∣ err) (small : |err| < m)
    (root : err = 0 → den ∣ lead) (nz : lead ≠ 0) (big : |lead| < den) : False := by
  have z : err = 0 := by
    by_contra h
    exact small.not_ge (Int.le_of_dvd (abs_pos.mpr h) (toAbs dv))
  exact big.not_ge (Int.le_of_dvd (abs_pos.mpr nz) (toAbs (root z)))

#print axioms row
#print axioms precision
#print axioms round
#print axioms complementary
#print axioms roots
#print axioms tail
end Granville.Repeat34
