import FirstPrimes.QuarterObstruction

/-! The oriented lattice line in both blocks of single-block.md.
For the odd block double the modulus, using parity. The final theorem
combines the two bounds on a surviving list, expressed by hypotheses. -/
namespace LineOverlap

/-- After orienting by x-y=d*s>0, the entire modular condition
reduces to one equality on representatives in the open interval. -/
theorem one_line {x y s z d q : ℤ} (hz : 0 < z) (hd : z < d)
    (hs : 0 < s) (hxy : x-y=d*s) (hx : x < q) (hy : -q < y) :
    d*q ∣ z*y - (z-d)*x ↔ x = z*s ∧ y = -(d-z)*s := by
  have id : z*y - (z-d)*x = d*(x-z*s) := by
    rw [show y = x - d*s by omega]
    ring
  rw [id]
  constructor
  · intro h
    have div := Int.dvd_of_mul_dvd_mul_left (by omega : d ≠ 0) h
    have pos := mul_pos hz hs
    have pos' := mul_pos (sub_pos.mpr hd) hs
    rw [sub_mul] at pos'
    have eq : x-z*s = 0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div (by omega)
    rw [neg_mul, sub_mul]
    omega
  · rintro ⟨h,_⟩
    rw [h, sub_self, mul_zero]
    exact dvd_zero _

/-- The two overlap obstructions together rule out a surviving
nonterminal list of length K throughout the explicit range. -/
theorem combine {p q K : ℕ} (hp : 0 < p)
    (shortList : p^2 ≤ K) (longList : p ≤ 150 * (q / K + 1)) (hq : K < q)
    (range : q < p^2 ∨ 150 * (q / p^2 + 1) < p) : False := by
  have h := Nat.div_le_div_left shortList (pow_pos hp 2) (a := q)
  omega

#print axioms one_line
#print axioms combine
end LineOverlap
