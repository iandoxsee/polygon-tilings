import TerminalTrace

namespace Granville.TwoPlaceNorm

abbrev F := ZMod 2

/-- Select two common edges to avoid both zero pairs. -/
theorem extensionChoices : ∀ a b c d : F, ∃ x y : F,
    (a+x ≠ 0 ∨ b+y ≠ 0) ∧ (c+x ≠ 0 ∨ d+y ≠ 0) := by
  decide +kernel

/-- Shape of a symmetric function on two bits with zero rectangle sum. -/
theorem symmetricAffine : ∀ p q r : F, p+q+q+r = 0 →
    ∀ a b : F, (if a = b then (if a = 0 then p else r) else q) =
      p+(p+q)*(a+b) := by
  decide +kernel

/-- A matching triple yields the symmetric two-coordinate Kummer matrix. -/
def act (r t s x y : F) := ((r+t)*x+r*y, r*x+(r+s)*y)

theorem invertible : ∀ r s t : F, (r*s+r*t+t*s=1) →
    ∀ x y : F, act r t s x y = (0,0) → (x,y)=(0,0) := by
  decide +kernel

/-- For the pair I, [[0,1],[1,1]], the two terminal diagonals
cannot be absorbed by one common discrepancy unless the slope is zero. -/
theorem diagonal : ∀ x y u v : F,
    act 0 1 1 x y = (u,u) →
    act 1 1 0 x y = (0,v) → u = 0 ∧ v = 0 := by
  decide +kernel

#print axioms extensionChoices
#print axioms symmetricAffine
#print axioms invertible
#print axioms diagonal
end Granville.TwoPlaceNorm
