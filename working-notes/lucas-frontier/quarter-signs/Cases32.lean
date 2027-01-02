import RealTail32
namespace Granville.Real32
open Audit28 Rigidity29 LayerPrimitive
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

def yy (P Q : ℤ) := (if 0<Q then P^2-4*Q else P^2)+|Q|

def cert (P Q : ℤ) (n : ℕ) : Bool :=
  if P ≠ 0 ∧ Q ≠ 0 ∧ 4*Q<P^2 ∧ P.natAbs.Coprime Q.natAbs then
    let B4 := max (P.natAbs^2) (4*Q.natAbs)
    let t := payload P Q n
    if 4*(yy P Q).toNat^(n.totient/2) ≤ n*B4^4 then
      decide (B4^4 < 4*t ∨ t.sqrt^2 ≠ t)
    else true
  else true

def box (n r s : ℕ) := ∀ i : Fin (2*r+1), ∀ j : Fin (2*s+1),
    cert ((i.val:ℤ)-r) ((j.val:ℤ)-s) n = true

instance (n r s : ℕ) : Decidable (box n r s) := by unfold box; infer_instance

theorem largeBox : box 36 14 51 ∧ box 42 14 51 := by decide +kernel
theorem smallBox : ∀ i : Fin 121, 30 < i.val →
    2^(i.val.totient/2 - 4) ≤ 64*i.val → box i.val 5 7 := by decide +kernel
end Granville.Real32
