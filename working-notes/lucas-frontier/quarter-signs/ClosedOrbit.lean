import OrbitDescent
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Two

namespace Granville.ClosedOrbit

variable {R : Type*} [CommRing R] [CharP R 2]

/-- The derivative identity before division by f'². -/
theorem sampleAS (x a f fi df dfi : R) (hf : f = (x+a)*fi)
    (hd : df = fi+(x+a)*dfi) : fi^2 + fi*df = f*dfi := by
  rw [hf, hd]
  have two : (2:R) = 0 := by simpa using CharP.cast_eq_zero R 2
  linear_combination fi^2 * two

/-- The pair identity before division by (x+a)²(x+b)².
    D is the digit of a-b, L and M those of x-a and x-b. -/
theorem pair (x a b dx da db D L M : R)
    (hD : (a+b)^2 * D = da+db+b*(a+b))
    (hL : (x+a)^2 * L = dx+da+a*(x+a))
    (hM : (x+b)^2 * M = dx+db+b*(x+b)) :
    D*(a+b)^2 + (a+b)*(x+a) = L*(x+a)^2 + M*(x+b)^2 := by
  have two : (2:R) = 0 := by simpa using CharP.cast_eq_zero R 2
  linear_combination hD - hL - hM +
    (a*b - dx) * two

theorem sumDigit {ι : Type*} (s : Finset ι) (C L D : ι → R) (i : ι)
    (total : ∑ j ∈ s, C j = 1) (zero : ∑ j ∈ s, L j = 0)
    (pairs : ∀ j ∈ s, D j * (C i + C j)^2 + (C i + C j)*C j =
      L i * (C j)^2 + L j * (C i)^2) :
    (∑ j ∈ s, D j * (C i + C j)^2) + (C i + 1) = L i := by
  have sqsum : ∀ t : Finset ι, (∑ j ∈ t, C j)^2 = ∑ j ∈ t, (C j)^2 := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq, ih,
          show (2:R) = 0 from CharP.cast_eq_zero R 2, zero_mul, zero_mul, add_zero]
  have eq := Finset.sum_congr (s₁ := s) rfl pairs
  simp_rw [add_mul, ← pow_two, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← sqsum, total, zero, one_pow, mul_one, zero_mul, add_zero] at eq
  exact eq

/-- Shallow input turns into an Artin–Schreier equation independent of the branch. -/
theorem shallow (u S a b : R) (hu : S*u^2 + u = 1)
    (hb : b^2+b = u^2*(S*a+a^2)) : (b+u*a)^2 + (b+u*a) = a := by
  have two : (2:R) = 0 := by simpa using CharP.cast_eq_zero R 2
  linear_combination hb + a*hu + (b*u*a+u^2*a^2) *
    two


open Polynomial

theorem twice (p : R[X]) : derivative (derivative p) = 0 := by
  have two : (2:R) = 0 := by simpa using CharP.cast_eq_zero R 2
  ext n
  rw [coeff_derivative, coeff_derivative, coeff_zero, Nat.cast_add, Nat.cast_one]
  rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
  · rw [hm, Nat.cast_add, ← two_mul (m:R), two, zero_mul, zero_add, one_add_one_eq_two, two, mul_zero, zero_mul]
  · rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, two, zero_mul, zero_add,
        Nat.cast_one, one_add_one_eq_two, two, mul_zero]

/-- Any nonempty proper subset of the roots gives a nonzero derivative sum.
The two products correspond to the selected and complementary roots. -/
theorem noRelation {K : Type*} [Field K] [CharP K 2] [DecidableEq K]
    (s : Finset K) (q : K[X]) (dq : derivative q ≠ 0)
    (ds : derivative (∏ b ∈ s, (X - C b)) ≠ 0) :
    (∑ i ∈ s, derivative ((∏ b ∈ s.erase i, (X - C b))*q)) ≠ 0 := by
  rw [← map_sum, ← Finset.sum_mul]
  have iden : (∑ i ∈ s, ∏ b ∈ s.erase i, (X - C b)) =
      derivative (∏ b ∈ s, (X - C b)) := by
    rw [derivative_prod_finset]
    simp only [derivative_X_sub_C, mul_one]
  rw [iden, derivative_mul, twice, zero_mul, zero_add]
  exact mul_ne_zero ds dq

theorem rootDerivative {K : Type*} [Field K] [DecidableEq K] (s : Finset K)
    (h : s.Nonempty) : derivative (∏ b ∈ s, (X - C b)) ≠ 0 := by
  obtain ⟨a,ha⟩ := h
  rw [← Finset.mul_prod_erase s _ ha, derivative_mul, derivative_X_sub_C, one_mul]
  intro bad
  have e := congrArg (eval a) bad
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self,
    zero_mul, add_zero, eval_zero, eval_prod] at e
  exact (Finset.prod_ne_zero_iff.mpr fun b hb =>
    sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm) e

theorem imageTest {A B T : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup T]
    (AS : A →+ B) (test : A →+ T) (x : A) :
    (∃ y, AS y = AS x ∧ test y = 0) ↔ ∃ z, AS z = 0 ∧ test z = test x := by
  constructor
  · rintro ⟨y,hy,ey⟩
    exact ⟨x-y, by rw [map_sub,hy,sub_self], by rw [map_sub,ey,sub_zero]⟩
  · rintro ⟨z,hz,ez⟩
    exact ⟨x-z, by rw [map_sub,hz,sub_zero], by rw [map_sub,ez,sub_self]⟩

#print axioms twice
#print axioms noRelation
#print axioms rootDerivative
#print axioms imageTest

/-- If the orbit norm is a common bit and fixes all mask vectors,
    an Artin–Schreier fibre has a unique norm-zero representative. -/
theorem uniqueBranch {B : Type*} [AddCommGroup B] (as norm : B →+ B)
    (fixed : ∀ x, as x = 0 → norm x = x)
    {u v : B} (rhs : as u = as v) (common : norm u = norm v) : u = v := by
  have eq := fixed (u-v) (by rw [map_sub, rhs, sub_self])
  rw [map_sub,common,sub_self] at eq
  exact sub_eq_zero.mp eq.symm

#print axioms uniqueBranch

#print axioms sampleAS
#print axioms pair
#print axioms sumDigit
#print axioms shallow
end Granville.ClosedOrbit
