import RealTail32
namespace Granville.Real32
open Audit28 Rigidity29 LayerPrimitive
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

theorem degreeTest : ∀ i : Fin 256, 30 < i.val →
    2^(i.val.totient/2 - 4) ≤ 64*i.val →
    i.val ≤ 120 ∧ (8^(i.val.totient/2-4) ≤ 64*i.val → i.val = 36 ∨ i.val = 42) := by
  decide +kernel

#print axioms degreeTest
end Granville.Real32
