import Envelope28
import OldBound
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
namespace Granville.Envelope
open Real Finset OldBound Polynomial
variable {a b : ℂ} {m n d : ℕ}

set_option maxHeartbeats 800000

private lemma ratio (x : ℝ) (hx : 0 < x) :
    exp x / (exp x-1) ≤ (x+2)^2 / (x*(x+4)) := by
  have e : 0 < exp x-1 := by linarith [add_one_le_exp x]
  rw [div_le_div_iff₀ e (by positivity)]
  nlinarith [quadratic_le_exp_of_nonneg hx.le]

lemma charge (hm : 0 < m) (hd : 0 < d) :
    log (exp ((d:ℝ)/m)/(exp ((d:ℝ)/m)-1)) ≤ cost (2*m) d := by
  have p : (0:ℝ) < m := by exact_mod_cast hm
  have q : (0:ℝ) < d := by exact_mod_cast hd
  have u : (0:ℝ) < d/m := by positivity
  have e : 0 < exp ((d:ℝ)/m)-1 := by linarith [add_one_le_exp ((d:ℝ)/m)]
  apply (log_le_log (by positivity) (ratio _ u)).trans
  unfold cost step
  push_cast
  rw [← log_div (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  field_simp
  ring

private lemma compare {E z : ℝ} (ep : 1 < E) (lo : 1-1/E ≤ z) (hi : z ≤ 1+1/E) :
    |log z| ≤ log (E/(E-1)) := by
  have e : 0 < E := by linarith
  have g : 0 < E-1 := by linarith
  rw [show 1-1/E = (E-1)/E by field_simp] at lo
  have pos := lt_of_lt_of_le (div_pos g e) lo
  rw [abs_le,← log_inv, inv_div]
  refine ⟨log_le_log (by positivity) lo,log_le_log pos (hi.trans ?_)⟩
  rw [show 1+1/E = (E+1)/E by field_simp,div_le_div_iff₀ e g]
  nlinarith

def stretch (m : ℕ) (a : ℂ) : ℂ := (exp (1/(m:ℝ)):ℂ)*a

lemma size (m : ℕ) (a : ℂ) : ‖stretch m a‖ = exp (1/(m:ℝ))*‖a‖ := by
  rw [stretch,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]

lemma residual (hm : 0 < m) (pa : 0 < ‖a‖) (ab : ‖b‖ ≤ ‖a‖) (hd : 0<d) :
    stretch m a ^ d - b^d ≠ 0 ∧
    |log ‖stretch m a ^ d - b^d‖ - d * log ‖stretch m a‖| ≤ cost (2*m) d := by
  let E := exp ((d:ℝ)/m)
  have ep : 1 < E := Real.one_lt_exp_iff.mpr (by positivity)
  have e : 0 < E := by linarith
  have p : 0 < ‖stretch m a‖ := by rw [size]; positivity
  have t : ‖stretch m a‖^d = E * ‖a‖^d := by
    rw [size,mul_pow,← Real.exp_nat_mul, mul_one_div]
  have h : ‖b^d‖ ≤ 1/E * ‖stretch m a‖^d := by
    rw [t,← mul_assoc,one_div,inv_mul_cancel₀ e.ne',one_mul,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ab _
  have w := norm_sub_norm_le (stretch m a ^ d) (b^d)
  have v := norm_sub_le (stretch m a ^ d) (b^d)
  rw [norm_pow] at w v
  have y : 0 < ‖stretch m a‖^d := by positivity
  have lo : 1-1/E ≤ ‖stretch m a ^ d - b^d‖ / ‖stretch m a‖^d := by
    rw [le_div_iff₀ y]; linarith
  have hi : ‖stretch m a ^ d - b^d‖ / ‖stretch m a‖^d ≤ 1+1/E := by
    rw [div_le_iff₀ y]; linarith
  have z : 0 < ‖stretch m a ^ d - b^d‖ := by
    have l : 0 < (1-1/E) := sub_pos.mpr ((div_lt_one e).mpr ep)
    exact pos_of_mul_pos_left (by rw [div_eq_mul_inv] at lo; exact l.trans_le lo)
      (by positivity : 0 ≤ (‖stretch m a‖^d)⁻¹)
  refine ⟨norm_pos_iff.mp z,?_⟩
  have c := (compare ep lo hi).trans (charge hm hd)
  rw [log_div z.ne' y.ne', log_pow] at c
  exact c

lemma outward (m : ℕ) (ab : ‖b‖ ≤ ‖a‖) :
    exp (1/(2*(m:ℝ))) * ‖a-b‖ ≤ ‖stretch m a-b‖ := by
  let t := exp (1/(m:ℝ))
  have t1 : 1 ≤ t := one_le_exp (by positivity)
  have e : exp (1/(2*(m:ℝ)))^2 = t := by
    rw [sq,← exp_add,show 1/(2*(m:ℝ))+1/(2*m)=1/m by ring]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow, e, show stretch m a = t • a by simp [t,stretch,Complex.real_smul],
    norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < t)]
  have h := pow_le_pow_left₀ (norm_nonneg b) ab 2
  have v : 0 ≤ t * ‖a‖^2 - ‖b‖^2 := by nlinarith [sq_nonneg ‖a‖]
  nlinarith only [mul_nonneg (sub_nonneg.mpr t1) v]

end Granville.Envelope
