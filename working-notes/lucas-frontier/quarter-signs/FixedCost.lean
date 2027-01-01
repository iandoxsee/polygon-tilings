import BalancedSplit
import CyclotomicBase
import Discard

open Real NumberField Module LucasContact OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Unbounded
noncomputable section
namespace Granville
variable {n m k : ℕ} {L : List ℕ} {P Q : ℤ}

/-- The only numerical input to this version. -/
def FixedCost (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (B K : Type) [Field B] [NumberField B] [Field K] [NumberField K]
    [Algebra B K], finrank B K ≤ 2 → ∀ x : K, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1+1/128)*(rad x + charge B K) + C * cost (1/8) B

theorem fixed_exists (abc : SharpHigherAbc) : ∃ C, FixedCost C :=
  relative abc (by norm_num) (by norm_num) (by decide)

theorem eighth (hk : 0 < k) :
    ∃ z : ℝ, 1 ≤ z ∧ z^8 = k ∧ log k ≤ 4*z := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  let z := (k:ℝ) ^ (1/8 : ℝ)
  have h1 : 1 ≤ z := one_le_rpow hk1 (by norm_num)
  have hp : 0 < z := by linarith
  have h8 : z^8 = k := by
    unfold z
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  refine ⟨z,h1,h8,?_⟩
  have b := log_le_sub_one_of_pos (show 0 < z/2 by positivity)
  rw [log_div hp.ne' (by norm_num)] at b
  rw [← h8, log_pow]
  norm_num
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma log_limits (s : Balanced n m k L) {z : ℝ} (lo : 1 ≤ z) (small : log k ≤ 4*z) :
    log (2*m:ℝ) ≤ 9*z ∧ log (2*n:ℝ) ≤ 13*z ∧ L.length * log 2 ≤ 4*z := by
  have hk : (0:ℝ) < k := by exact_mod_cast s.posK
  have hm : (0:ℝ) < m := by exact_mod_cast s.posM
  have m9 : (m:ℝ) ≤ 9*k := by exact_mod_cast s.size
  have t := log_le_log (show (0:ℝ) < 2*m by positivity)
    (show (2:ℝ)*m ≤ 2^5*k by linarith)
  rw [log_mul (by norm_num : (2:ℝ)^5 ≠ 0) hk.ne',log_pow] at t
  have lm : log (2*m:ℝ) ≤ 9*z := by
    norm_num at t
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine ⟨lm,?_,?_⟩
  · rw [s.eq,Nat.cast_mul,← mul_assoc,log_mul (by positivity) hk.ne']
    linarith
  have len := log_le_log (show (0:ℝ) < 2^L.length by positivity)
    (show (2:ℝ)^L.length ≤ k by exact_mod_cast s.count)
  rw [log_pow] at len
  exact len.trans small

lemma cyclo_cost (s : Balanced n m k L) {z : ℝ} (lo : 1 ≤ z) (pow : z^8 = k)
    (lm : log (2*m:ℝ) ≤ 9*z) (B : Type) [Field B] [NumberField B]
    (deg : finrank ℚ B ≤ 2*m) (disc : normalizedLogDiscriminant B / 2 ≤ log (2*m:ℝ)) :
    cost (1/8) B ≤ 38*z^2 := by
  have hz : 0 < z := by linarith
  have fz : (finrank ℚ B:ℝ)^(1/8:ℝ) ≤ 2*z := by
    have aux : (finrank ℚ B:ℝ) ≤ (2*z)^8 := by
      rw [mul_pow,pow]
      linarith [show (finrank ℚ B:ℝ) ≤ 2*m by exact_mod_cast deg,
        show (m:ℝ) ≤ 9*k by exact_mod_cast s.size, Nat.cast_nonneg (α:=ℝ) k]
    apply (rpow_le_rpow (by positivity) aux (by norm_num : (0 : ℝ) ≤ 1/8)).trans
    rw [← rpow_natCast_mul (by positivity)]
    norm_num
  unfold cost
  apply le_trans (mul_le_mul_of_nonneg_left
    (show 1 + normalizedLogDiscriminant B ≤ 19*z by linarith) (by positivity))
  nlinarith [mul_le_mul_of_nonneg_right fz (show 0 ≤ 19*z by positivity)]

lemma cost_gap {C z h R D k : ℝ} (hc : 0 ≤ C) (lo : 1 ≤ z)
    (budget : 2*R ≤ 65/33*k*h+69*z)
    (bound : D ≤ 38*z^2) (abc : k*h ≤ (1+1/128)*R + C*D) :
    k*h ≤ 5200*(C+1)*z^2 := by
  linarith only [budget,abc,mul_le_mul_of_nonneg_left bound hc,show z ≤ z^2 by nlinarith,
    sq_nonneg z, show 0 ≤ C*z^2 by positivity]

#print axioms fixed_exists
#print axioms cost_gap
end Granville
