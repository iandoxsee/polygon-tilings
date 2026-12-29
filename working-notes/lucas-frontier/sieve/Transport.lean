import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace FirstPrimes.Transport
open Finset

-- Each residue y has 2M eligible crossings, i = start y + b*j.
-- The term depending on the upper endpoint has been absorbed in top.
def correction (a b p v : ℤ) (start top : ℕ → ℤ) (y j : ℕ) : ℤ :=
  top y - (((start y + b*j)*p - a*y + v) / (a*b))

theorem shift (a b p v M d : ℤ) (start top : ℕ → ℤ) (y j : ℕ)
    (hab : a*b ≠ 0) (hm : M = a*d) :
    top y - (((start y + b*(j+M))*p - a*y + v) / (a*b)) =
      correction a b p v start top y j - d*p := by
  unfold correction
  rw [show (start y + b*((j:ℤ)+M))*p - a*y + v =
      (start y+b*j)*p-a*y+v + (a*b)*(d*p) by rw [hm]; ring,
      Int.add_mul_ediv_left _ _ hab]
  ring

theorem even_block (a b M : ℕ) (p v d : ℤ) (start top : ℕ → ℤ)
    (hab : (a:ℤ)*b ≠ 0) (hm : (M:ℤ) = a*d) (he : Even (b*M)) :
    Even (∑ y ∈ range b, ∑ j ∈ range (M+M),
      correction a b p v start top y j) := by
  let f := correction a b p v start top
  have hs (y j : ℕ) : f y (M+j) = f y j - d*p := by
    change correction _ _ _ _ _ _ _ _ = _
    rw [Nat.add_comm]
    unfold f correction
    push_cast
    exact shift a b p v M d start top y j hab hm
  have row (y : ℕ) : (∑ j ∈ range (M+M), f y j) =
      2 * (∑ j ∈ range M, f y j) - M*(d*p) := by
    rw [sum_range_add]
    simp_rw [hs]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    ring
  change Even (∑ y ∈ range b, ∑ j ∈ range (M+M), f y j)
  simp_rw [row]
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, ← mul_assoc,
      ← Nat.cast_mul]
  obtain ⟨z,hz⟩ := he
  rw [hz, Nat.cast_add]
  exact ⟨(∑ y ∈ range b, ∑ j ∈ range M, f y j) - z * (d*p), by ring⟩

#print axioms shift
#print axioms even_block
end FirstPrimes.Transport
