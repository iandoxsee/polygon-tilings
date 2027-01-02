import LucasEndpoint
import Mathlib.Analysis.Complex.ExponentialBounds

/- Comparing both integer cutoffs with exp(exp(exp x)), including all rounding.
   This module does not import either version of the effective height proof. -/
noncomputable section
namespace Granville.Tower37
open Real

def tower (x : ℝ) := ⌈exp (exp (exp x))⌉₊
def bits (x : ℝ) (d : ℕ) : ℕ := 2 ^ ⌈(⌈exp x⌉₊:ℝ)^d / log 2⌉₊
def cutoff (b r t : ℕ) := ⌈exp (1000*(b:ℝ)^r + 2*(b:ℝ)^t)⌉₊

lemma bitBounds (x : ℝ) (d : ℕ) :
    (⌈exp x⌉₊:ℝ)^d ≤ log (bits x d) ∧ log (bits x d) ≤ (⌈exp x⌉₊:ℝ)^d + 1 := by
  rw [bits, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have p := log_pos (by norm_num : (1:ℝ) < 2)
  constructor
  · exact (div_le_iff₀ p).mp (Nat.le_ceil _)
  · have h := Nat.ceil_lt_add_one (show 0 ≤ (⌈exp x⌉₊:ℝ)^d / log 2 by positivity)
    have h' := (lt_div_iff₀ p).mp (sub_lt_iff_lt_add.mpr h)
    linarith only [h', log_two_lt_d9]

lemma oldLower : tower 1200009 ≤ cutoff (bits 4000 300) 10000 7000 := by
  let b := bits 4000 300
  have bp : (0:ℝ) < b := by unfold b bits; positivity
  have h : exp 1200000 ≤ log b := by
    apply le_trans _ (bitBounds 4000 300).1
    have a := pow_le_pow_left₀ (exp_pos 4000).le (Nat.le_ceil (exp 4000)) 300
    rw [← exp_nat_mul] at a
    norm_num at a
    exact a
  have nine : exp 9 ≤ 10000 := by
    have a := pow_le_pow_left₀ (exp_pos 1).le (show exp 1 ≤ 2.75 by linarith [exp_one_lt_d9]) 9
    rw [← exp_nat_mul] at a
    norm_num at a
    linarith
  apply Nat.ceil_mono
  apply exp_le_exp.mpr
  calc
    exp (exp 1200009) ≤ (b:ℝ)^10000 := by
      rw [← le_log_iff_exp_le (by positivity), log_pow, Nat.cast_ofNat,
        show (1200009:ℝ) = 9 + 1200000 by norm_num, exp_add]
      exact mul_le_mul nine h (exp_pos _).le (by norm_num)
    _ ≤ _ := by
      change _ ≤ 1000*(b:ℝ)^10000 + 2*(b:ℝ)^7000
      linarith only [pow_nonneg bp.le 10000,pow_nonneg bp.le 7000]

private lemma extra : 101 ≤ exp 4.785 := by
  have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 4
  rw [← exp_nat_mul] at a
  norm_num at a
  rw [show (4.785:ℝ) = 4 + 0.785 by norm_num, exp_add]
  have b : 2 ≤ exp 0.785 := by
    linarith only [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.785)]
  exact le_trans (by norm_num) (mul_le_mul a b (by norm_num) (exp_pos _).le)

lemma newUpper : cutoff (bits 320 215) 100 70 ≤ tower 68805 := by
  let b := bits 320 215
  have b1 : (1:ℝ) ≤ b := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (by unfold b bits; positivity))
  have bp : (0:ℝ) < b := zero_lt_one.trans_le b1
  have ce : (⌈exp 320⌉₊:ℝ) ≤ exp 320.001 := by
    rw [show (320.001:ℝ) = 320 + 0.001 by norm_num, exp_add]
    have a : 1000 ≤ exp 320 := by
      linarith only [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 320)]
    linarith only [Nat.ceil_lt_add_one (exp_pos 320).le, a,
      mul_le_mul_of_nonneg_left (add_one_le_exp 0.001) (exp_pos 320).le]
  have h := pow_le_pow_left₀ (by positivity) ce 215
  rw [← exp_nat_mul] at h
  norm_num at h
  have l : log b ≤ exp 68800.215 + 1 := by
    apply (bitBounds 320 215).2.trans
    norm_num
    exact h
  apply Nat.ceil_mono
  apply exp_le_exp.mpr
  calc
    1000*(b:ℝ)^100 + 2*(b:ℝ)^70 ≤ 1002 * (b:ℝ)^100 := by
      linarith only [pow_le_pow_right₀ b1 (by decide : 70 ≤ 100)]
    _ ≤ exp (exp 68805) := by
      rw [← log_le_iff_le_exp (by positivity), log_mul (by norm_num) (by positivity),
        log_pow, Nat.cast_ofNat, show (68805:ℝ) = 4.785 + 68800.215 by norm_num, exp_add]
      linarith only [l, log_le_self (by norm_num : (0:ℝ) ≤ 1002),
        add_one_le_exp 68800.215, mul_le_mul_of_nonneg_right extra (exp_pos 68800.215).le]

#print axioms oldLower
#print axioms newUpper
end Granville.Tower37
