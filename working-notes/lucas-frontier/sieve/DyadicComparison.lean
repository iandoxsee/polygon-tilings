import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Comparing two identities in a binary group algebra and a four-term
obstruction at a character. The proof in the group algebra
never cancels a factor, so zero divisors cause no difficulty.
Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.DyadicComparison

section Ring

variable {A : Type*} [CommRing A] {D F G R V h E : A}

/-- Eliminating the common term works even when the multiplier D is a
zero divisor. G can be the image of F under any involution. -/
theorem eliminate (h₁ : D * (F*G + R) = 0) (h₂ : D * V * G = 0) :
    D * R * V = 0 := by
  calc
    _ = D * (F*G + R) * V - D * V * G * F := by ring
    _ = 0 := by rw [h₁,h₂,zero_mul,zero_mul,sub_zero]

theorem compare_rows [CharP A 2] (h₁ : (1+h)^2 * (F*G + R) = 0)
    (h₂ : (1+h)^2 * V * G = 0) (sq : R^2 = E) :
    (1+h^2) * E * V = 0 := by
  have he := eliminate h₁ h₂
  rw [CharTwo.add_sq,one_pow] at he
  calc
    _ = (1+h^2) * R * V * R := by rw [← sq]; ring
    _ = 0 := by rw [he,zero_mul]

end Ring

section Field

variable {K : Type*} [Field K] {a b c d : K}

/-- In every field the two vanishing sums force a pair of opposites.
The factorization is the identity e₁(ab+bc+ca)−e₃=(a+b)(b+c)(c+a). -/
theorem opposite_pair (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (s : a+b+c+d = 0) (r : a⁻¹+b⁻¹+c⁻¹+d⁻¹ = 0) :
    a+b = 0 ∨ b+c = 0 ∨ c+a = 0 := by
  have h : (a+b)*((b+c)*(c+a)) = 0 := by
    calc
      _ = (a+b+c+d)*(a*b+b*c+c*a) -
          (a⁻¹+b⁻¹+c⁻¹+d⁻¹)*(a*b*c*d) := by field_simp; ring
      _ = 0 := by rw [s,r,zero_mul,zero_mul,sub_zero]
  simpa only [mul_eq_zero] using h

/-- In characteristic two, opposites coincide. The four values must
therefore split into two equal pairs, even allowing repetitions. -/
theorem paired [CharP K 2] (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (s : a+b+c+d = 0) (r : a⁻¹+b⁻¹+c⁻¹+d⁻¹ = 0) :
    (a = b ∧ c = d) ∨ (b = c ∧ a = d) ∨ (c = a ∧ b = d) := by
  rcases opposite_pair ha hb hc hd s r with ab | bc | ca
  · exact Or.inl ⟨CharTwo.add_eq_zero.mp ab,
      CharTwo.add_eq_zero.mp (by rwa [ab,zero_add] at s)⟩
  · exact Or.inr (Or.inl ⟨CharTwo.add_eq_zero.mp bc,
      CharTwo.add_eq_zero.mp (by rwa [add_assoc a b c,bc,add_zero] at s)⟩)
  · have ac : a+c = 0 := by rwa [add_comm]
    exact Or.inr (Or.inr ⟨CharTwo.add_eq_zero.mp ca,
      CharTwo.add_eq_zero.mp (by rwa [add_right_comm a b c,ac,zero_add] at s)⟩)

/-- Distinctness of just the first three values suffices. -/
theorem inverse_sum_ne_zero [CharP K 2] (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (s : a+b+c+d = 0) :
    a⁻¹+b⁻¹+c⁻¹+d⁻¹ ≠ 0 := by
  intro r
  rcases paired ha hb hc hd s r with h | h | h
  · exact ab h.1
  · exact bc h.1
  · exact ca h.1

/-- Even when the two multipliers differ, at least one must vanish
if both the row and its inversion are annihilated. -/
theorem one_multiplier_vanishes [CharP K 2] {u v : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (h : u * (a+b+c+d) = 0) (h' : v * (a⁻¹+b⁻¹+c⁻¹+d⁻¹) = 0) :
    u = 0 ∨ v = 0 := by
  rcases mul_eq_zero.mp h with hu | hs
  · exact Or.inl hu
  exact Or.inr ((mul_eq_zero.mp h').resolve_right
    (inverse_sum_ne_zero ha hb hc hd ab bc ca hs))

end Field

#print axioms eliminate
#print axioms compare_rows
#print axioms opposite_pair
#print axioms paired
#print axioms inverse_sum_ne_zero
#print axioms one_multiplier_vanishes

end FirstPrimes.DyadicComparison
