import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring

/-! Folded residue parity in odd fibers.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
open Finset
variable {K : Type*} [Field K] [CharP K 2]

def W (K : Type*) [Field K] (N x : ℕ) : K := ↑(min x (N-x))

theorem oddLifts (K : Type*) [Field K] [CharP K 2] {h r m : ℕ}
    (hr : r < h) (ho : Odd m) :
    (∑ k ∈ range m, W K (m*h) (r+k*h)) = W K h r := by
  obtain ⟨t,rfl⟩ := ho
  induction t with
  | zero => simp
  | succ t ih =>
    let n := 2*t+1
    change (∑ k ∈ range (n+2), W K ((n+2)*h) (r+k*h)) = W K h r
    have a : (n+2)*h = n*h+h+h := by ring
    have b (k : ℕ) : r+(k+1)*h = r+k*h+h := by ring
    have lo : W K ((n+2)*h) r = (r:K) := by
      unfold W
      rw [a, min_eq_left (by omega)]
    have hi : W K ((n+2)*h) (r+(n+1)*h) = (↑(h-r) : K) := by
      unfold W
      rw [a, b, min_eq_right (by omega)]
      congr 1
      omega
    have shift (k : ℕ) (hk : k ∈ range n) :
        W K ((n+2)*h) (r+(k+1)*h) = W K (n*h) (r+k*h) + h := by
      have le := Nat.mul_le_mul_right h (Nat.succ_le_of_lt (mem_range.mp hk))
      rw [Nat.succ_mul] at le
      unfold W
      rw [a,b, ← Nat.cast_add]
      congr 1
      omega
    rw [sum_range_succ, sum_range_succ', hi, sum_congr rfl shift, sum_add_distrib]
    have hn : (n:K) = 1 := by simp [n, two_mul, CharTwo.add_self_eq_zero]
    have ht : (∑ k ∈ range n, W K (n*h) (r+k*h)) = W K h r := ih
    simp only [ht, zero_mul, add_zero, lo, sum_const, card_range, nsmul_eq_mul,
      hn, one_mul, Nat.cast_sub hr.le, sub_eq_add_neg, CharTwo.neg_eq]
    ring_nf
    simp [mul_two, CharTwo.add_self_eq_zero]

theorem fiberSum (K : Type*) [Field K] [CharP K 2] {h m : ℕ}
    (hh : 0 < h) (ho : Odd m) (a : ℕ) :
    (∑ x ∈ range (m*h), if h ∣ 1+a*x then W K (m*h) x else 0) =
      ∑ r ∈ range h, if h ∣ 1+a*r then W K h r else 0 := by
  let F (x : ℕ) := if h ∣ 1+a*x then W K (m*h) x else 0
  have e : (∑ x ∈ range (m*h), F x) =
      ∑ r ∈ range h, ∑ k ∈ range m, F (r+k*h) := by
    rw [← sum_product']
    refine sum_bij' (fun x _ => (x%h,x/h)) (fun z _ => z.1+z.2*h) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hh),
        mem_range.mpr ((Nat.div_lt_iff_lt_mul hh).mpr (mem_range.mp hx))⟩
    · intro z hz
      obtain ⟨hr,hk⟩ := mem_product.mp hz
      have he := Nat.mul_le_mul_right h (Nat.succ_le_of_lt (mem_range.mp hk))
      rw [Nat.succ_mul] at he
      have := mem_range.mp hr
      exact mem_range.mpr (show z.1+z.2*h < m*h by omega)
    · intro x _
      exact Nat.mod_add_div' x h
    · intro z hz
      have hp := mem_range.mp (mem_product.mp hz).1
      simp [Nat.add_mul_div_right _ _ hh, Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hp]
    · intro x _
      simp only [Nat.mod_add_div']
  rw [show (∑ x ∈ range (m*h), if h ∣ 1+a*x then W K (m*h) x else 0)
    = ∑ x ∈ range (m*h), F x from rfl, e]
  refine sum_congr rfl ?_
  intro r hr
  have hv (k : ℕ) : h ∣ 1+a*(r+k*h) ↔ h ∣ 1+a*r := by
    rw [mul_add, ← add_assoc, ← mul_assoc]
    simp only [Nat.dvd_iff_mod_eq_zero, Nat.add_mul_mod_self_right]
  by_cases ht : h ∣ 1+a*r
  · simpa only [F,hv,ht,if_true] using oddLifts K (mem_range.mp hr) ho
  · simp [F,hv,ht]
