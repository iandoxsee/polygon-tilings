import DyadicLift
import Mathlib.Data.Fintype.Pigeonhole

namespace Granville.OrbitScale

/-- Two multiples lie in one box, giving a nonzero difference modulo p.
    This uses no assumption that p is prime. -/
theorem scale {p M n : ℕ} (hp : 0 < p) (hm : 0 < M) (room : M^n < p)
    (v : Fin n → ℕ) :
    ∃ a b : Fin p, a ≠ b ∧ ∀ i,
      (M : ℤ) * |(((a.val * v i) % p : ℕ) : ℤ) - (((b.val * v i) % p : ℕ) : ℤ)| < p := by
  let r (a : Fin p) (i : Fin n) := a.val * v i % p
  let box (a : Fin p) (i : Fin n) : Fin M :=
    ⟨M * r a i / p, (Nat.div_lt_iff_lt_mul hp).mpr
      (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hp) hm)⟩
  obtain ⟨a,b,diff,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by
    simpa [Fintype.card_fun] using room)
  refine ⟨a,b,diff,?_⟩
  intro i
  have same : M * r a i / p = M * r b i / p := congrArg Fin.val (congrFun eq i)
  have u := Nat.lt_mul_div_succ (M*r a i) hp
  have w := Nat.lt_mul_div_succ (M*r b i) hp
  have j := Nat.mul_div_le (M*r a i) p
  have k := Nat.mul_div_le (M*r b i) p
  rw [same, Nat.mul_add, Nat.mul_one] at u
  rw [Nat.mul_add, Nat.mul_one] at w
  rw [same] at j
  change (M : ℤ) * |(r a i : ℤ) - r b i| < p
  rw [← abs_of_nonneg (Nat.cast_nonneg M : (0:ℤ) ≤ M), ← abs_mul, mul_sub]
  rw [← Nat.cast_mul, ← Nat.cast_mul, abs_lt]
  omega

/-- The uniformizer adjustment is a square in the full field. -/
theorem negativeUniformizer {K : Type*} [Field K] (u : K) (h : u ≠ 0) :
    -(2-(u^2+(u^2)⁻¹)) = (u-u⁻¹)^2 := by
  field_simp
  ring

theorem positiveTrace {K : Type*} [Field K] (u : K) (h : u ≠ 0) :
    2+(u^2+(u^2)⁻¹) = (u+u⁻¹)^2 := by
  field_simp
  ring
/-- Integer margin for the truncation at every sampling stride. -/
theorem strideBudget (h c r t : ℕ) (ht : 1 ≤ t) (hc : h*(r+7)+3 ≤ c) :
    h*(3+t*(c+r+2)) < (h+1)*(c*t-2) := by
  have lo : 2 ≤ c*t := by
    have aux : 2 ≤ c := by omega
    exact aux.trans (Nat.le_mul_of_pos_right c ht)
  have z := Nat.mul_le_mul_left t hc
  have w := Nat.mul_le_mul_right (5*h+3) ht
  rw [Nat.mul_sub]
  have hl := Nat.mul_le_mul_left (h+1) lo
  ring_nf at z w hl ⊢
  omega

#print axioms strideBudget
#print axioms scale
#print axioms negativeUniformizer
#print axioms positiveTrace
end Granville.OrbitScale
