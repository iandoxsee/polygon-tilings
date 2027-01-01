import ClosedOrbit

namespace Granville.JointRadical
variable {R : Type*} [CommRing R] [CharP R 2]

/-- h is the residue of the half-difference. C includes the
    correction for stripping the power of two from a nonunit. -/
theorem edge (h L M b D q C : R)
    (prod : L + M = D + q)
    (digit : (1+h)^2 * L + h^2 * M = b^2 + C) :
    L = b^2 + C + h^2 * (D + q) := by
  have two : (2:R) = 0 := CharP.cast_eq_zero R 2
  linear_combination digit - h^2 * prod - (h*L+h^2*(D+q))*two

/-- Vertex terms and the rational parameter digit cancel. -/
theorem triangle (x y z p q r t a b c : R) :
    (x + (a+b)^2*t + p+q) + (y + (b+c)^2*t + q+r) +
      (z + (c+a)^2*t + r+p) = x+y+z := by
  have two : (2:R) = 0 := CharP.cast_eq_zero R 2
  linear_combination ((a^2+b^2+c^2+a*b+b*c+c*a)*t+p+q+r)*two

theorem propagate (a b : ℕ → R) (lam : R)
    (step : ∀ i, b i ^ 2 + b i = lam*(a i + a (i+1))) (n : ℕ) :
    (∑ i ∈ Finset.range n, b i)^2 + (∑ i ∈ Finset.range n, b i) =
       lam*(a 0 + a n) := by
  have two : (2:R) = 0 := CharP.cast_eq_zero R 2
  induction n with
  | zero => simp [← two_mul, two]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linear_combination ih + step n +
      (lam*a n + (∑ i ∈ Finset.range n, b i)*b n)*two

/-- Constancy of all triangle sums through one vertex forces
    the edge labelling to be a vertex sum plus one common bit. -/
theorem fan {I : Type*} [DecidableEq I] (E : I → I → R)
    (sym : ∀ i j, E i j = E j i) (o : I) (k : R)
    (tri : ∀ i j, i ≠ o → j ≠ o → i ≠ j → E o i + E i j + E j o = k) :
    ∃ u : I → R, ∀ i j, i ≠ j → E i j = u i + u j + k := by
  have two : (2:R) = 0 := CharP.cast_eq_zero R 2
  refine ⟨fun i => if i = o then k else E o i, ?_⟩
  intro i j hij
  by_cases hi : i = o
  · subst i
    simp [hij.symm]
    linear_combination -k*two
  by_cases hj : j = o
  · subst j
    simp [hi]
    linear_combination sym i o - k*two
  simp only [hi, hj, ↓reduceIte]
  rw [sym o j]
  linear_combination tri i j hi hj hij - (E o i + E j o)*two

omit [CharP R 2] in
theorem eliminate {A I : Type*} [AddCommGroup A] (S : Finset I)
    (rows : I → A →+ R) (goal : A →+ R)
    (cert : ∀ v, ∑ i ∈ S, rows i v = goal v)
    (v : A) (eqs : ∀ i ∈ S, rows i v = 0) : goal v = 0 := by
  rw [← cert]
  exact Finset.sum_eq_zero eqs

#print axioms edge
#print axioms triangle
#print axioms propagate
#print axioms fan
#print axioms eliminate
end Granville.JointRadical
