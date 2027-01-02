import TraceScreen

namespace Granville.Anchor
open TraceScreen

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

theorem twoScreens :
    passed 827 1 2 3 1 414 276 = true ∧
    passed 941 2 4 466 471 706 418 = true := by
  decide +kernel

-- A coordinate in any torsion-free additive group.  The logarithm
-- estimates and the existence of the points are separate hypotheses.
theorem nextCoordinate {A : Type*} [AddCommGroup A] [IsAddTorsionFree A]
    (W R b d w r : A) (hW : W = 8 • w)
    (hR : R = -(4 • b) + 8 • r) (hd : 2 • d = W - R) :
    d = 2 • b + 4 • (w - r) := by
  apply nsmul_right_injective (show (2 : ℕ) ≠ 0 by decide)
  dsimp only
  rw [hd,hW,hR]
  abel

theorem headCoordinate {A : Type*} [AddCommGroup A] [IsAddTorsionFree A]
    (W R b q u d w r k : A) (hW : W = -(2 • q) + 8 • w)
    (hR : R = -(2 • b) - 4 • u + 8 • r)
    (hq : b - q = 2 • k) (hd : 2 • d = W - R) :
    d = 2 • (k + u) + 4 • (w - r) := by
  apply nsmul_right_injective (show (2 : ℕ) ≠ 0 by decide)
  dsimp only
  rw [hd,hW,hR,show b = 2 • k + q from sub_eq_iff_eq_add.mp hq]
  abel

#print axioms twoScreens
#print axioms nextCoordinate
#print axioms headCoordinate
end Granville.Anchor
