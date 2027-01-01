import RecursiveNorm

namespace Granville.PatternNorm
variable {B V C T : Type*} [CommRing B] [CharP B 2] [AddCommGroup V]

omit [CharP B 2] in
/-- Check that cloned vertices have the same row of differences.
    For each test the three entries come from the three edges
    incident to the replaced vertex. -/
theorem clone (P : T → (C → B) →+ V)
    (separates : ∀ u, (∀ t, P t u = 0) → ∀ i j, u i = u j)
    (u v : C → B) (agree : ∀ t, P t u = P t v) (i j : C) :
    u i - v i = u j - v j := by
  apply separates (u-v) _ i j
  intro t
  rw [map_sub,agree t,sub_self]

omit [CharP B 2] in
/-- The left-null equation for two copies of the same pattern.
    Intermediate vertices can be chosen afresh for each test. -/
theorem isolate (w : B →+ V) (x y : B) (a b : V)
    (h : w x + a = b) (k : w y + a = b) : w (x-y) = 0 := by
  rw [map_sub,add_right_cancel (h.trans k.symm),sub_self]

/-- With vertex terms removed, the full six-edge tests force
    every disjoint pairing to be zero. -/
theorem vanish {I : Type*} (P : T → (C → B) →+ V)
    (separates : ∀ u, (∀ t, P t u = 0) → ∀ i j, u i = u j)
    (D : I → I → C) (u : I → B) (k : C → B)
    (passed : ∀ t, P t k = 0) (a b c e : I) :
    (u a + u c + k (D a c)) + (u b + u c + k (D b c)) +
    (u a + u e + k (D a e)) + (u b + u e + k (D b e)) = 0 := by
  have two : (2:B)=0 := CharP.cast_eq_zero B 2
  have h := separates k passed
  rw [h (D a c) (D b e),h (D b c) (D b e),h (D a e) (D b e)]
  linear_combination (u a + u b + u c + u e + 2*k (D b e))*two

/-- The relative trace at an even centre is an Artin-Schreier
    difference of the odd-centre trace downstairs. -/
theorem relative {K : Type*} [Field K] [CharP K 2]
    (x y z : K) (hx : x ≠ 0) (hy : y ≠ 0) (hz : 1+z ≠ 0)
    (sum : x+y=z) (prod : x*y = (1+z)^2) :
    1/x + 1/y = 1/(1+z) + (1/(1+z))^2 := by
  have two : (2:K)=0 := CharP.cast_eq_zero K 2
  field_simp
  linear_combination (1+z)^2 * sum - (2+z)*prod - (1+z)^2 * two

/-- If the shorter Gram function for y+y^2 vanishes at every
    nonzero lag then the even autocorrelations of y are constant.
    Only the odd lags up to the antipodal position are needed. -/
theorem antipode (h : ℕ → B) (n : ℕ)
    (one : h 0 = 1) (zero : h (2*n)=0)
    (step : ∀ i < n, h (2*i) + h (2*i+2) = 0) [Nontrivial B] : False := by
  have aux : ∀ j ≤ n, h (2*j) = 1 := by
    intro j
    induction j with
    | zero => intro; exact one
    | succ j ih =>
      intro lt
      have e := step j lt
      rw [ih (by omega)] at e
      rw [Nat.mul_succ]
      have two : (2:B)=0 := CharP.cast_eq_zero B 2
      linear_combination e - two
  exact one_ne_zero ((aux n le_rfl).symm.trans zero)

#print axioms clone
#print axioms isolate
#print axioms vanish
#print axioms relative
#print axioms antipode
end Granville.PatternNorm
