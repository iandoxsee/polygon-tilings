import LucasEndpoint
import Mathlib.Analysis.Complex.ExponentialBounds

/- Rounding estimates for the cutoff. No effective height assumptions. -/
noncomputable section
namespace Granville.DoubleLog38
open Real

def bits (s d : ℕ) := (2:ℕ)^⌈(s:ℝ)^d / log 2⌉₊
def limit (b : ℕ) := (2:ℕ)^(1443 * b^100)

theorem logBits (s d : ℕ) :
    (s:ℝ)^d ≤ log (bits s d) ∧ log (bits s d) < (s:ℝ)^d + 0.7 := by
  rw [bits, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have p := log_pos (by norm_num : (1:ℝ) < 2)
  constructor
  · exact (div_le_iff₀ p).mp (Nat.le_ceil _)
  · have h := Nat.ceil_lt_add_one (show 0 ≤ (s:ℝ)^d / log 2 by positivity)
    have h' := (lt_div_iff₀ p).mp (sub_lt_iff_lt_add.mpr h)
    linarith only [h',log_two_lt_d9]

private theorem cost :
    0 < log (1443 * log 2) ∧ log (1443 * log 2) < 7 := by
  refine ⟨log_pos (by linarith only [log_two_gt_d9]), ?_⟩
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show 2.7 ≤ exp 1 by linarith only [exp_one_gt_d9]) 7
  rw [← exp_nat_mul] at h
  norm_num at h
  apply (log_lt_iff_lt_exp (by positivity)).mpr
  linarith only [h, log_two_lt_d9]

theorem roundTrip (s d : ℕ) :
    100*(s:ℝ)^d < log (log (limit (bits s d))) ∧
    log (log (limit (bits s d))) < 100*(s:ℝ)^d + 77 := by
  have h := logBits s d
  have hb : 0 < (bits s d:ℝ) := by unfold bits; positivity
  rw [limit, Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_pow, mul_right_comm, log_mul (by positivity) (by positivity), log_pow,
      Nat.cast_ofNat]
  constructor <;> linarith only [h.1,h.2,cost.1,cost.2]

def N := limit (bits (10^10) 103)

theorem bracket :
    (10:ℝ)^1032 < log (log N) ∧ log (log N) < (10:ℝ)^1032 + 77 := by
  have t := roundTrip (10^10) 103
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,
    show (100:ℝ) = 10^2 by norm_num,← pow_add] at t
  exact t

theorem roundBound {n : ℕ}
    (hn : exp (exp ((10:ℝ)^1032 + 77)) ≤ n) : N ≤ n := by
  have h : 1 < (N:ℝ) := by
    unfold N limit bits
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact one_lt_pow₀ (by norm_num) (by positivity)
  have l := (log_lt_iff_lt_exp (log_pos h)).mp bracket.2
  exact Nat.cast_le.mp (((log_lt_iff_lt_exp (zero_lt_one.trans h)).mp l).le.trans hn)

def decimal (m : ℕ) := (10:ℕ)^(10^m)

private lemma decimalLog (m : ℕ) :
    log (log (decimal m)) = m * log 10 + log (log 10) := by
  rw [decimal, Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_pow, Nat.cast_ofNat,
    log_mul (by positivity) (by positivity),log_pow]

private lemma decimal_pos (m : ℕ) : 1 < (decimal m:ℝ) := by
  rw [decimal, Nat.cast_pow, Nat.cast_ofNat]
  exact one_lt_pow₀ (by norm_num) (by positivity)

private lemma log10 : 2.2 ≤ log 10 ∧ log 10 ≤ 3 := by
  constructor
  · rw [show (10:ℝ) = 2^3 * (5/4) by norm_num, log_mul (by norm_num) (by norm_num),
      log_pow, Nat.cast_ofNat]
    linarith only [log_two_gt_d9, one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 5/4)]
  · rw [log_le_iff_le_exp (by norm_num),show (3:ℝ) = 1.5+1.5 by norm_num,exp_add]
    nlinarith only [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.5)]

theorem decimalBounds : decimal (10^1031) < N ∧ N ≤ decimal (5*10^1031) := by
  have m : (77:ℝ) ≤ 10^1031 := le_trans (by norm_num : (77:ℝ) ≤ 10^2)
    (pow_le_pow_right₀ (by norm_num) (by decide))
  have h := bracket
  rw [show (1032:ℕ) = 1031+1 by rfl,pow_succ] at h
  have small : (3:ℝ) ≤ 10^1031 := le_trans (by norm_num) m
  constructor
  · have u : log (log (decimal (10^1031))) < log (log N) := by
      rw [decimalLog,Nat.cast_pow,Nat.cast_ofNat]
      apply lt_trans _ h.1
      generalize (10:ℝ)^1031 = t at small ⊢
      linarith only [small, mul_le_mul_of_nonneg_left log10.2
        (show 0 ≤ t by linarith only [small]),log_le_self (log_nonneg (by norm_num : (1:ℝ) ≤ 10)),log10.2]
    have hn : 1 < (N:ℝ) := by
      unfold N limit bits
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact one_lt_pow₀ (by norm_num) (by positivity)
    exact Nat.cast_lt.mp ((log_lt_log_iff (zero_lt_one.trans (decimal_pos _)) (zero_lt_one.trans hn)).mp
      ((log_lt_log_iff (log_pos (decimal_pos _)) (log_pos hn)).mp u))
  · apply roundBound
    rw [← le_log_iff_exp_le (zero_lt_one.trans (decimal_pos _)),
      ← le_log_iff_exp_le (log_pos (decimal_pos _)), decimalLog, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_pow,Nat.cast_ofNat,show (1032:ℕ) = 1031+1 by rfl,pow_succ]
    generalize (10:ℝ)^1031 = t at m ⊢
    linarith only [m,mul_le_mul_of_nonneg_left log10.1 (show 0 ≤ t by linarith only [m]),
      log_nonneg (show 1 ≤ log 10 by linarith only [log10.1])]

#print axioms bracket
#print axioms decimalBounds
end Granville.DoubleLog38
