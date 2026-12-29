import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace FirstPrimes.PadeDet
open Finset
def alt (b : ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ j ∈ range (b+1), (-1:ℚ)^j * b.choose j * f j

theorem alt_step (b : ℕ) (f : ℕ → ℚ) :
    alt (b+1) f = alt b f - alt b (fun j => f (j+1)) := by
  have e : (∑ j ∈ range (b+1), (-1:ℚ)^(j+1) * b.choose (j+1) * f (j+1)) + f 0 =
      alt b f := by
    unfold alt
    conv => rhs; rw [sum_range_succ']
    rw [sum_range_succ]
    simp
  unfold alt
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ,Nat.cast_add,mul_add,add_mul,sum_add_distrib,
    Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul]
  rw [add_assoc,e]
  have q : (∑ j ∈ range (b+1), (-1:ℚ)^(j+1) * b.choose j * f (j+1)) =
      -alt b (fun j => f (j+1)) := by simp [alt,pow_succ,← sum_neg_distrib]
  rw [q]
  unfold alt
  ring

def H (b k : ℕ) := alt b (fun j => 1 / ((k:ℚ)-j))

theorem H_step (b k : ℕ) : H (b+1) (k+1) = H b (k+1) - H b k := by
  unfold H
  rw [alt_step]
  simp

theorem H_exact (b k : ℕ) (h : b < k) :
    (k.descFactorial (b+1) : ℚ) * H b k = (-1:ℚ)^b * b.factorial := by
  induction b generalizing k with
  | zero =>
    have nz : (k:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [H,alt]
    exact mul_inv_cancel₀ nz
  | succ b ih =>
    cases k with
    | zero => omega
    | succ k =>
      have a := ih (k+1) (by omega)
      have c := ih k (by omega)
      rw [H_step,mul_sub]
      have h1 : ((k+1).descFactorial (b+1+1) : ℚ) * H b (k+1) =
          ((k:ℚ)-b) * ((-1:ℚ)^b * b.factorial) := by
        rw [Nat.descFactorial_succ,Nat.succ_sub_succ,Nat.cast_mul,
            Nat.cast_sub (by omega : b ≤ k),mul_assoc,a]
      have h2 : ((k+1).descFactorial (b+1+1) : ℚ) * H b k =
          ((k:ℚ)+1) * ((-1:ℚ)^b * b.factorial) := by
        rw [Nat.succ_descFactorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc,c]
      rw [h1,h2,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      ring

theorem H_ne (b k : ℕ) (h : b < k) : H b k ≠ 0 := by
  intro hz
  have e := H_exact b k h
  rw [hz,mul_zero] at e
  exact (mul_ne_zero (pow_ne_zero b (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) e.symm


/-- Subtract P(k) before dividing by k-j. At the first unmatched index
k=a+b+1, P(j)=(-1/2-k+1+j)_b/(1/2-k)_b is a polynomial of degree b.
The quotient Q has degree at most b-1, hence zero b-th difference. -/
theorem endpoint (b k : ℕ) (h : b < k) (P Q : ℕ → ℚ)
    (rem : ∀ j ≤ b, P j = P k + ((k:ℚ)-j)*Q j)
    (vanish : alt b Q = 0) (nonzero : P k ≠ 0) :
    alt b (fun j => P j / ((k:ℚ)-j)) ≠ 0 := by
  have he : alt b (fun j => P j / ((k:ℚ)-j)) = P k * H b k + alt b Q := by
    unfold H alt
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    have nz : (k:ℚ)-j ≠ 0 := sub_ne_zero.mpr (by
      intro eq
      have : k=j := Nat.cast_injective eq
      omega)
    dsimp only
    rw [rem j (by omega),add_div,mul_div_cancel_left₀ _ nz]
    simp only [div_eq_mul_inv]
    ring
  rw [he,vanish,add_zero]
  exact mul_ne_zero nonzero (H_ne b k h)


open Polynomial

/-- Taking one finite difference removes the leading term. -/
theorem lower (P : ℚ[X]) (b : ℕ) (bound : P.natDegree ≤ b+1) :
    (P - P.comp (X+C 1)).natDegree ≤ b := by
  let D := P - P.comp (X+C 1)
  have deg : (P.comp (X+C 1)).natDegree = P.natDegree := by
    rw [natDegree_comp,natDegree_X_add_C,mul_one]
  have hd : D.natDegree ≤ P.natDegree := by
    exact (natDegree_sub_le _ _).trans (max_le le_rfl deg.le)
  change D.natDegree ≤ b
  by_contra! bad
  have eq : D.natDegree = P.natDegree := by omega
  have h : D.coeff P.natDegree = 0 := by
    rw [show D = P - P.comp (X+C 1) from rfl, coeff_sub, coeff_natDegree,
      ← deg, coeff_natDegree, leadingCoeff_comp (by rw [natDegree_X_add_C]; decide),
      leadingCoeff_X_add_C, one_pow, mul_one, sub_self]
  rw [← eq,coeff_natDegree,leadingCoeff_eq_zero] at h
  rw [h,natDegree_zero] at bad
  omega

theorem finite_difference (P : ℚ[X]) (b : ℕ) (bound : P.natDegree < b) :
    alt b (fun j => P.eval (j : ℚ)) = 0 := by
  cases b with
  | zero => omega
  | succ b =>
    induction b generalizing P with
    | zero =>
      rw [eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by omega),alt_step]
      simp
    | succ b ih =>
      rw [alt_step]
      have h := ih _ (Nat.lt_succ_of_le (lower P b (by omega)))
      simpa only [alt, eval_sub,eval_comp,eval_add,eval_C,eval_X,
        mul_sub, sum_sub_distrib,Nat.cast_add,Nat.cast_one] using h

/-- A degree-b numerator divided by k-j has a nonzero b-th difference
if it is nonzero at k. Subtraction of the constant P(k) is exact. -/
theorem endpoint_poly (P : ℚ[X]) (b k : ℕ) (h : b < k)
    (bound : P.natDegree ≤ b) (nonzero : P.eval (k : ℚ) ≠ 0) :
    alt b (fun j => P.eval (j : ℚ) / ((k:ℚ)-j)) ≠ 0 := by
  by_cases hb : b=0
  · subst b
    have c := eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by omega)
    rw [c,eval_C] at nonzero
    rw [c]
    simp [alt,nonzero,h.ne']
  let Q := P /ₘ (X-C (k:ℚ))
  have qdeg : (-Q).natDegree < b := by
    unfold Q
    rw [natDegree_neg, natDegree_divByMonic P (monic_X_sub_C _), natDegree_X_sub_C]
    omega
  refine endpoint b k h (fun j => P.eval (j : ℚ)) (fun j => (-Q).eval (j : ℚ))
    ?_ (finite_difference _ _ qdeg) nonzero
  intro j _
  have eq : C (P.eval (k : ℚ)) + (X-C (k:ℚ))*Q = P := by
    rw [← modByMonic_X_sub_C_eq_C_eval]
    exact modByMonic_add_div _ (monic_X_sub_C _)
  have e := congrArg (eval (j:ℚ)) eq
  rw [eval_add,eval_C,eval_mul,eval_sub,eval_X,eval_C] at e
  dsimp only
  rw [eval_neg,← e]
  ring

end FirstPrimes.PadeDet
#print axioms FirstPrimes.PadeDet.H_ne
#print axioms FirstPrimes.PadeDet.finite_difference
#print axioms FirstPrimes.PadeDet.endpoint_poly
