import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace AlignedSlopes

theorem same_floor (v j d r l : ℕ) (hd : 0 < d) (hj : j < v) (hr : r * d = 1 + l * v) :
    (r * j) / v = (l * j) / d := by
  have hv : 0 < v := by omega
  have he : r * j * d = j + v * (l*j) := by
    calc
      _ = r*d*j := by ring
      _ = _ := by rw [hr]; ring
  have h : (r*j*d)/v = l*j := by
    rw [he, Nat.add_mul_div_left _ _ hv, Nat.div_eq_of_lt hj, zero_add]
  calc
    _ = (r*j*d)/(v*d) := (Nat.mul_div_mul_right _ _ hd).symm
    _ = _ := by rw [← Nat.div_div_eq_div_mul, h]

theorem impossible (n v d r s l : ℕ) (S : Finset ℕ) (hd : 0 < d) (hr : r*d = 1 + l*n) (hs : s*d = 1 + l*v)
    (bound : ∀ j ∈ S, j < v) (hvn : v ≤ n) (upper : (∑ j ∈ S, (r*j)/n) % 2 = 1)
    (lower : (∑ j ∈ S, ((s*j)/v + j/v)) % 2 = 0) : False := by
  have e : (∑ j ∈ S, (r*j)/n) = ∑ j ∈ S, ((s*j)/v + j/v) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hv := bound j hj
    rw [same_floor n j d r l hd (lt_of_lt_of_le hv hvn) hr, same_floor v j d s l hd hv hs, Nat.div_eq_of_lt hv, add_zero]
  rw [e,lower] at upper
  contradiction

#print axioms impossible
end AlignedSlopes
