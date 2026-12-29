import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-! Consecutive blocks of the weighted Pascal matrix, over any commutative
ring. In particular the coefficient c need not be invertible. -/
namespace FirstPrimes.Normal
open Matrix
variable {R : Type*} [CommRing R]

def entry (c : R) (i j : ℕ) := (i.choose j:R)*c^(i-j)
def pascal (c : R) (s k : ℕ) : Matrix (Fin k) (Fin k) R :=
  of (fun i j => entry c (s+i) j)

theorem entry_step (c : R) (i j : ℕ) :
    entry c (i+1) (j+1) - c*entry c i (j+1) = entry c i j := by
  unfold entry
  rw [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ,add_mul]
  by_cases hi : j < i
  · rw [show i-j=i-(j+1)+1 by omega,pow_succ];ring
  · rw [Nat.choose_eq_zero_of_lt (show i < j+1 by omega),Nat.cast_zero];ring

theorem entry_zero (c : R) (i : ℕ) : entry c i 0 = c^i := by
  simp [entry]

/-- Subtract c times the preceding original row. The first column
vanishes below the top and the trailing block is the smaller problem. -/
theorem det_pascal (c : R) (s k : ℕ) : (pascal c s k).det = c^(s*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let A := pascal c s (k+1)
    let B : Matrix (Fin (k+1)) (Fin (k+1)) R := of fun i j =>
      Fin.cases (A 0 j) (fun r => A r.succ j - c*A r.castSucc j) i
    have e0 (j : Fin (k+1)) : B 0 j = A 0 j := by simp [B]
    have e1 (i : Fin k) (j : Fin (k+1)) :
        B i.succ j = A i.succ j - c*A i.castSucc j := by simp [B]
    have eq : det A = det B := by
      apply det_eq_of_forall_row_eq_smul_add_pred (fun _ => c)
      · exact fun j => (e0 j).symm
      · intro i j
        rw [e1,sub_add_cancel]
    have col (i : Fin k) : B i.succ 0 = 0 := by
      rw [e1]
      simp only [A,pascal,of_apply,Fin.val_succ,Fin.coe_castSucc,Fin.val_zero,
        entry_zero,← add_assoc,pow_succ']
      ring
    have sub : B.submatrix Fin.succ Fin.succ = pascal c s k := by
      ext i j
      rw [submatrix_apply,e1]
      simp only [A,pascal,of_apply,Fin.val_succ,Fin.coe_castSucc,← add_assoc]
      exact entry_step c (s+i) j
    change det A = _
    rw [eq,det_succ_column_zero,Fin.sum_univ_succ,Fin.succAbove_zero,sub,ih,e0]
    simp only [col,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,Fin.val_zero,pow_zero,one_mul]
    change entry c (s+0) 0 * c^(s*k) = _
    rw [entry_zero,add_zero,mul_comm,← pow_add,Nat.mul_succ]

end FirstPrimes.Normal
#print axioms FirstPrimes.Normal.det_pascal
