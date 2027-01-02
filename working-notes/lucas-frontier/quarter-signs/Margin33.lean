import Real32
import Mathlib.RingTheory.Ideal.Operations

namespace Granville.Margin33

/-- If the last layer has even support away from a correction ideal,
any element of the half ideal including that correction supplies a twist. -/
theorem twist {R : Type*} [CommRing R] {a x : R} {I c : Ideal R}
    (h : Ideal.span {a} = I^2 * c) (hx : x ∈ I*c) :
    ∃ z ∈ c, x^2 = z*a := by
  have hi : x^2 ∈ Ideal.span {a} * c := by
    rw [h, show I^2*c*c=(I*c)*(I*c) by ring, sq]
    exact Ideal.mul_mem_mul hx hx
  rw [Ideal.mem_span_singleton_mul] at hi
  obtain ⟨z,hz,e⟩ := hi
  exact ⟨z,hz,by rw [mul_comm]; exact e.symm⟩

/-- The detector lemma at one residue field. The same rational seed
works at every place over a prime dividing the determinant. -/
theorem detector {K : Type*} [Field K] {P Q R S s z x : K}
    (hp : P ≠ 0) (hit : P^2*S=R^2*Q)
    (lift : x^2=z*(P^2-s*Q)) :
    IsSquare (z*(R^2-s*S)) := by
  refine ⟨x*R/P, ?_⟩
  rw [← sq, div_pow, mul_pow, lift]
  apply (eq_div_iff (pow_ne_zero 2 hp)).2
  linear_combination -z*s*hit

/-- The half-ideal box has the same radius after squaring in each
embedding, even when one conjugate is very close to zero. -/
theorem house {a x z C : ℝ} (ha : a ≠ 0)
    (lift : x^2=z*a) (box : |x| ≤ Real.sqrt (C*|a|)) (hc : 0 ≤ C) :
    |z| ≤ C := by
  have h := pow_le_pow_left₀ (abs_nonneg _) box 2
  rw [Real.sq_sqrt (mul_nonneg hc (abs_nonneg _)),← abs_pow,lift,abs_mul] at h
  exact le_of_mul_le_mul_right h (abs_pos.mpr ha)

/-- A prime detecting the real signs of two residue classes cannot
see a square product of classes with opposite signs. -/
theorem opposite {K : Type*} [Field K] {P Q R S s z x : K}
    (hp : P ≠ 0) (hit : P^2*S=R^2*Q)
    (lift : x^2=z*(P^2-s*Q))
    (same : IsSquare z) (unit : z ≠ 0) :
    IsSquare (R^2-s*S) := by
  obtain ⟨w,hw⟩ := detector hp hit lift
  obtain ⟨v,hv⟩ := same
  have vn : v ≠ 0 := by
    rintro rfl
    simp [hv] at unit
  refine ⟨w/v,?_⟩
  rw [div_mul_div_comm,← hv,← hw]
  field_simp

/-- The first prime hits Q, forcing the twist sign to be positive.
The second prime hits the other displacement, which cannot coexist
with a negative seed sign. No shared residue field is needed. -/
theorem two_places {K L : Type*} [Field K] [Field L]
    {P₁ s₁ z₁ x₁ : K} {P₂ Q₂ R S s₂ z₂ x₂ : L}
    (a : P₁ ≠ 0) (b : x₁^2=z₁*(P₁^2-s₁*0))
    (c : P₂ ≠ 0) (d : P₂^2*S=R^2*Q₂)
    (e : x₂^2=z₂*(P₂^2-s₂*Q₂))
    (agreement : IsSquare z₁ → IsSquare z₂) (u : z₂ ≠ 0)
    (neg : ¬IsSquare (R^2-s₂*S)) : False := by
  have sq : IsSquare z₁ := by
    refine ⟨x₁/P₁,?_⟩
    rw [← sq, div_pow,b]
    simp [a]
  exact neg (opposite c d e (agreement sq) u)

#print axioms two_places
#print axioms twist
#print axioms detector
#print axioms house
end Granville.Margin33
