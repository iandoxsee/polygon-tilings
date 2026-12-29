import PadePairs
import Mathlib.Data.Nat.Choose.Central

/-! The single integer multiplier used in the square-index manuscript. -/

namespace FirstPrimes.PadeDet
open Polynomial Finset
noncomputable section

def Whole (x : ℚ) : Prop := ∃ z : ℤ, (z:ℚ)=x
theorem Whole.nat (n : ℕ) : Whole n := ⟨n,Int.cast_natCast _⟩
theorem Whole.mul {x y : ℚ} (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact ⟨i*j,Int.cast_mul _ _⟩
theorem Whole.sum (S : Finset ℕ) (f : ℕ → ℚ) (h : ∀ j ∈ S, Whole (f j)) :
    Whole (∑ j ∈ S, f j) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert j S hj ih =>
    obtain ⟨i,ei⟩ := h j (mem_insert_self _ _)
    obtain ⟨k,ek⟩ := ih (fun r hr => h r (mem_insert_of_mem hr))
    exact ⟨i+k,by rw [Int.cast_add,ei,ek,sum_insert hj]⟩

theorem central (k : ℕ) : (4:ℚ)^k*c k = k.centralBinom := by
  induction k with
  | zero => simp [c]
  | succ k ih =>
    have e := congrArg (fun n : ℕ => (n:ℚ)) (Nat.succ_mul_centralBinom_succ k)
    dsimp only at e
    push_cast at e
    apply mul_left_cancel₀ (show (k:ℚ)+1 ≠ 0 by positivity)
    rw [e,← ih,pow_succ]
    linear_combination 4*(4:ℚ)^k*c_succ k

theorem c_int (a k : ℕ) (hk : k ≤ a) : Whole ((4:ℚ)^a*c k) := by
  rw [show a=(a-k)+k by omega,pow_add,mul_assoc,central]
  simpa using Whole.nat (4^(a-k)*k.centralBinom)

theorem scaled_R (a j : ℕ) : Whole ((2:ℚ)^j * R (-1/2-a) j) := by
  induction j with
  | zero => exact ⟨1,by simp⟩
  | succ j ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z*(-1-2*a+2*j),?_⟩
    push_cast
    rw [hz,R_succ,pow_succ]
    ring

theorem R_desc (k j : ℕ) (h : j ≤ k) :
    R (-(k:ℚ)) j * (-1)^j = (k.descFactorial j:ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [R_succ,pow_succ,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega),
      ← ih (by omega)]
    ring

theorem scale_int (a b j : ℕ) (hj : j ≤ b) :
    Whole ((2:ℚ)^b * (a+b).factorial * scale a b j) := by
  let n := a+b
  have hn : j ≤ n := by unfold n;omega
  have fac : ((n.factorial:ℚ) / R (-(n:ℚ)) j) = ((n-j).factorial:ℚ)*(-1)^j := by
    rw [div_eq_iff (R_neg _ _ hn),← Nat.factorial_mul_descFactorial hn,Nat.cast_mul,
        ← R_desc n j hn]
    ring
  have ha : Whole ((n.factorial:ℚ) / R (-(n:ℚ)) j) := by
    rw [fac]
    exact ⟨(n-j).factorial*(-1)^j,by push_cast; rfl⟩
  have hb : Whole ((2:ℚ)^(b-j)) := by simpa using Whole.nat (2^(b-j))
  convert (hb.mul (scaled_R a j)).mul ha using 1
  unfold scale n
  rw [show (2:ℚ)^b=(2:ℚ)^(b-j)*2^j by rw [← pow_add,Nat.sub_add_cancel hj]]
  ring

def multiplier (a b : ℕ) := 2^b * (a+b).factorial * 4^a

theorem multiplier_pos (a b : ℕ) : 0 < multiplier a b :=
  Nat.mul_pos (Nat.mul_pos (by positivity) (Nat.factorial_pos _)) (by positivity)

theorem B_int_base (a b j : ℕ) :
    Whole ((2:ℚ)^b * (a+b).factorial * (B a b).coeff j) := by
  rw [B,cut_coeff]
  by_cases hj : j ≤ b
  · rw [if_pos hj,mul_left_comm]
    exact Whole.mul ⟨(-1)^j*(b.choose j:ℤ),by push_cast; rfl⟩ (scale_int a b j hj)
  · exact ⟨0,by rw [if_neg hj,mul_zero,Int.cast_zero]⟩

theorem B_int (a b j : ℕ) : Whole ((multiplier a b : ℚ) * (B a b).coeff j) := by
  unfold multiplier
  push_cast
  rw [mul_comm _ ((4:ℚ)^a),mul_assoc]
  exact (show Whole ((4:ℚ)^a) by simpa using Whole.nat (4^a)).mul (B_int_base _ _ _)

theorem A_int (a b j : ℕ) : Whole ((multiplier a b : ℚ) * (A a b).coeff j) := by
  rw [A,cut_coeff]
  by_cases hj : j ≤ a
  · rw [if_pos hj,series_coeff _ _ _ hj,mul_sum]
    apply Whole.sum
    intro i _
    unfold multiplier
    push_cast
    rw [mul_mul_mul_comm]
    exact (B_int_base a b i).mul (c_int a (j-i) (by omega))
  · exact ⟨0,by rw [if_neg hj,mul_zero,Int.cast_zero]⟩

end
end FirstPrimes.PadeDet
#print axioms FirstPrimes.PadeDet.central
#print axioms FirstPrimes.PadeDet.A_int
#print axioms FirstPrimes.PadeDet.B_int
