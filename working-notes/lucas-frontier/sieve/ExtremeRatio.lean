import FirstPrimes.QuarterObstruction

/-! The four extreme ratios from short-orbit.md, after common scaling.
G is the quotient of the nonzero complex numbers by sign in the application. -/
namespace ExtremeRatio

theorem rectangle {G : Type*} [Group G] [DecidableEq G]
    (a b : G) (ha : a ≠ 1) (hb : b ≠ 1)
    (parity : ∀ x, Even ([1,a,b,a*b].count x)) :
    a = b ∧ a^2 = 1 ∧ b^2 = 1 := by
  have h : a*b = 1 := by
    by_contra hn
    have e := parity 1
    simp [ha, hb, hn] at e
  have eq : a = b := by
    by_contra ne
    have e := parity a
    rw [h] at e
    simp [Ne.symm ha, Ne.symm ne] at e
  subst b
  simp [sq,h]

/-- The inner and outer pairs cannot both be perpendicular.
The scalar y is the common imaginary part, k the outer abscissa. -/
theorem perpendicular {k y : ℝ} (hk : 1 < k)
    (outer : k*(-k) + y*y = 0) (inner : 1*(-1) + y*y = 0) : False := by
  nlinarith

#print axioms rectangle
#print axioms perpendicular
end ExtremeRatio
