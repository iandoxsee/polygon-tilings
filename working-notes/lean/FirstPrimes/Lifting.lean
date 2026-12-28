import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic

/-! Local rationality obstruction for the elliptic Chabauty calculations.

Think of R as the local ring of integers, σ as Frobenius, and red as reduction
modulo p or p². The target need not be a field. A and B encode proportionality
of the logarithms, t is the formal parameter of a nonzero displacement,
t * U its logarithm, p * L the reference logarithm, and t * V the change of
coordinate. This file does not construct the local logarithm or prove the
Mordell–Weil rank bounds.
-/
namespace FirstPrimes.Lifting

variable {R k : Type*} [CommRing R] [IsDomain R] [CommRing k]

/-- The cross product is invariant without dividing by the displacement
or reducing its valuation. This works even when both sides vanish modulo p. -/
theorem cross (σ : R →+* R) (M N U W : R)
    (hn : N ≠ 0) (hm : σ M = M) (hN : σ N = N)
    (h : M * U = N * W) :
    σ W * U = W * σ U := by
  have hs := congrArg σ h
  rw [map_mul, map_mul, hm, hN] at hs
  apply mul_left_cancel₀ hn
  linear_combination (σ U) * h - U * hs

/-- A nonfixed reduced product L * V excludes a fixed coordinate change.
No assumption that the proportionality coefficients are units is needed. -/
theorem moved (σ : R →+* R) (red : R →+* k)
    (A B p t U L V : R) (hb : B ≠ 0) (hp : p ≠ 0)
    (ha : σ A = A) (hB : σ B = B) (hP : σ p = p)
    (line : A * (t * U) = B * (p * L))
    (unit : IsUnit (red U)) (invariant : red (σ U) = red U)
    (change : red (σ (L * V)) ≠ red (L * V)) :
    σ (t * V) ≠ t * V := by
  intro fixed
  have eq : A * (t * V) * U = B * p * (L * V) := by
    linear_combination V * line
  have e := cross σ (A * (t * V)) (B * p) U (L * V) (mul_ne_zero hb hp)
    (by rw [map_mul, ha, fixed]) (by rw [map_mul, hB, hP]) eq
  have er := congrArg red e
  rw [map_mul red (σ (L * V)) U, map_mul red (L * V) (σ U), invariant] at er
  exact change (unit.mul_right_cancel er)

omit [IsDomain R] in
/-- The rank-one curve map. The sign of b may be either sign. -/
theorem curve (z v b c : R) (h : v^2 = z^4 + b*z^2 + c^2) :
    let X := b + 2*z^2 + 2*v
    (2*z*X)^2 = X * (X - (b+2*c)) * (X - (b-2*c)) := by
  dsimp
  linear_combination -4 * (b + 2*z^2 + 2*v) * h

omit [IsDomain R] in
/-- Cleared identity for the differential in the local rationality test. -/
theorem derivative (z v b c : R) (h : v^2 = z^4 + b*z^2 + c^2) :
    let X := b + 2*z^2 + 2*v
    X^2 - (b+2*c)*(b-2*c) = 4*X*v := by
  dsimp
  linear_combination -4 * h

/-- The exceptional disk at 36. Both nonconstant coefficients would need
to vanish modulo 25, which is impossible for any correction. -/
theorem disk36 (j : ZMod 25) : ¬ (5 + 5*j = 0 ∧ 20*j = 0) := by
  revert j
  decide

/-- The final CRT sieve at 24. Inputs are the allowed residues in the
four torsion cosets from the three reduction tables. -/
theorem sieve24 (j : ℕ) (t : Fin 4)
    (h5 : j % 4 = if t.val % 2 = 0 then 3 else 1)
    (h11 : j % 8 ∈ ([[0,1,3,4,5], [0,3,4,5,7], [0,1,4,5,7],
        [0,1,3,4,7]] : List (List ℕ))[t.val]'(by simp))
    (h19 : j % 8 ∈ ([[0,1,4,5,6], [0,2,3,4,7], [0,1,2,4,5],
        [0,3,4,6,7]] : List (List ℕ))[t.val]'(by simp)) :
    False := by
  have test : ∀ u : Fin 8, ∀ s : Fin 4,
      u.val % 4 = (if s.val % 2 = 0 then 3 else 1) →
      u.val ∈ ([[0,1,3,4,5], [0,3,4,5,7], [0,1,4,5,7],
        [0,1,3,4,7]] : List (List ℕ))[s.val]'(by simp) →
      u.val ∈ ([[0,1,4,5,6], [0,2,3,4,7], [0,1,2,4,5],
        [0,3,4,6,7]] : List (List ℕ))[s.val]'(by simp) → False := by
    decide
  apply test ⟨j%8, Nat.mod_lt _ (by decide)⟩ t _ h11 h19
  change (j % 8) % 4 = _
  rwa [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)]

end FirstPrimes.Lifting
