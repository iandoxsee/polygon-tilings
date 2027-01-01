import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import IndexSplit

noncomputable section
open Real IndexSplit
namespace Granville
variable {n k m : ℕ} {L : List ℕ} {h D f : ℝ}

lemma scale (hk : 1 ≤ (k:ℝ)) :
    ∃ z : ℝ, 1 ≤ z ∧ z^4 = k ∧ log k ≤ 2*z := by
  let z := (k:ℝ) ^ (1/4 : ℝ)
  have h1 : 1 ≤ z := one_le_rpow hk (by norm_num)
  have hp : 0 < z := by linarith
  have h4 : z^4 = k := by
    unfold z
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  refine ⟨z,h1,h4,?_⟩
  have b := log_le_sub_one_of_pos (show 0 < z/2 by positivity)
  rw [log_div hp.ne' (by norm_num)] at b
  rw [← h4, log_pow]
  norm_num
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma bound_logs (s : Split n 2 m k L) (hh : 1/3 ≤ h)
    (hd : D ≤ log (2*m : ℝ) + h) (hf : f ≤ 2*m) (hf' : 0 ≤ f) :
    f^(1/8 : ℝ)*(1+D) ≤ 50*√k*h ∧ log (8*n : ℝ) + 4*h ≤ 37*√k*h := by
  have hk : 1 ≤ (k : ℝ) := by exact_mod_cast s.posK
  have hm : (0:ℝ) < m := by exact_mod_cast s.posM
  obtain ⟨z,h1,h4,hlog⟩ := scale hk
  have hz : 0 < z := by linarith
  have hp : (0:ℝ) < k := by linarith
  have he : √(k:ℝ) = z^2 := by
    rw [← h4, show z^4 = (z^2)^2 by ring, sqrt_sq (by positivity)]
  have sm : (m:ℝ) ≤ 2^2*k^2 := by exact_mod_cast s.size
  have fz : f^(1/8:ℝ) ≤ 2*z := by
    have a' : f ≤ (2*z)^8 := by
      have : (k:ℝ)^2 = z^8 := by rw [← h4]; ring
      rw [mul_pow, ← this]
      nlinarith [sq_nonneg (k : ℝ)]
    apply (rpow_le_rpow hf' a' (by norm_num : (0 : ℝ) ≤ 1/8)).trans
    rw [← rpow_natCast_mul (by positivity)]
    norm_num
  have log2 := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have lm : log (2*m : ℝ) ≤ 3+4*z := by
    have a' := log_le_log (show (0:ℝ) < 2*m by positivity)
      (show (2:ℝ)*m ≤ 2^3*k^2 by linarith)
    rw [log_mul (by norm_num : (2:ℝ)^3 ≠ 0) (by positivity), log_pow, log_pow] at a'
    norm_num at a'
    linarith
  have ln : log (8*n : ℝ) ≤ 5+6*z := by
    have nn : 0 < n := s.eq.symm ▸ Nat.mul_pos s.posM s.posK
    have b : (8:ℝ)*n ≤ 2^5*k^3 := by
      rw [s.eq, Nat.cast_mul]
      linarith [mul_le_mul_of_nonneg_right sm hp.le]
    have a' := log_le_log (by positivity) b
    rw [log_mul (by norm_num : (2:ℝ)^5 ≠ 0) (by positivity), log_pow, log_pow] at a'
    norm_num at a'
    linarith
  have hh' : 0 < h := by linarith
  have zh : z/3 ≤ z*h := by nlinarith
  have hh1 : h ≤ z*h := by nlinarith
  rw [he]
  constructor
  · have D' : 1+D ≤ 25*z*h := by linarith
    calc
      _ ≤ f^(1/8:ℝ)*(25*z*h) := mul_le_mul_of_nonneg_left D' (by positivity)
      _ ≤ 2*z*(25*z*h) := mul_le_mul_of_nonneg_right fz (by positivity)
      _ = _ := by ring
  · have : z*h ≤ z^2*h := mul_le_mul_of_nonneg_right (by nlinarith) hh'.le
    linarith
#print axioms bound_logs

