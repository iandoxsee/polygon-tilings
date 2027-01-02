import Balance35

namespace Granville.Disk35

/-- Homogenizing the exact square in the coordinate P²/Q.
The exponent of the numerator is a difference in the odd-degree case,
so we express the two cases separately. -/
theorem evenModel {K : Type*} [Field K] {F c m Q : K} {h : ℕ}
    (factor : F = c*m^2) :
    c * (m / Q^h)^2 = F / Q^(2*h) := by
  rw [factor,div_pow,← mul_div_assoc,mul_comm 2 h,pow_mul]

theorem oddModel {K : Type*} [Field K] {F c m P Q : K} {h : ℕ}
    (factor : F = c*m^2) :
    c * (P*m / Q^(h+1))^2 = P^2/Q * (F / Q^(2*h+1)) := by
  rw [factor,div_pow,mul_pow,div_mul_div_comm,← pow_succ',← pow_mul]
  rw [show (h+1)*2 = 2*h+1+1 by omega]
  ring

/-- Normalized secant of the integrated terms through cubic order.
At p=3 the term in c remains at the same scale as the term in b. -/
theorem secant {K : Type*} [Field K] (a b c s : K) :
    (a+b*(3*s)/2+c*(3*s)^2/3) - (a+b*3/2+c*3^2/3) =
      (3*s-3)*(b/2+(s+1)*c) := by
  by_cases h : (3:K) = 0
  · simp [h]
  by_cases h' : (2:K) = 0
  · rw [h']
    simp only [div_zero]
    field_simp
    ring
  field_simp
  ring

/-- The second direction cannot disappear in dimension at least three.
Use translated coordinates so the three basic directions are coordinate axes. -/
theorem transverse {K : Type*} [Field K] (a b c t u : K) (h : a ≠ 0) :
    ¬ (b + t*c = u ∧ a + t*b = 0 ∧ t*a = 0) := by
  rintro ⟨_,s,r⟩
  have := (mul_eq_zero.mp r).resolve_right h
  subst t
  simp [h] at s

/-- A single dual functional for a double disc excludes every possible
residue of the third point, including when it is closer to either endpoint. -/
theorem exclude {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) (l : V →ₗ[K] K) {a b : V}
    (ann : ∀ x ∈ W, l x = 0) (nz : l a ≠ 0) (z : l b = 0) (s : K) :
    a + s • b ∉ W := by
  intro h
  have k := ann _ h
  simp [z,nz] at k

#print axioms evenModel
#print axioms oddModel
#print axioms secant
#print axioms transverse
#print axioms exclude
end Granville.Disk35
