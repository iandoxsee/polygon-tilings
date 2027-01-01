import FaceTest
import Mathlib.Data.Nat.Squarefree

namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m : ℕ} {s : List ℕ}
variable {p w : ℕ}

def short8 (a b : ZMod 8) (j : ℕ) :=
  (runPair a b j).1 * (runPair (a^3-3*a*b) (b^3) j).1

def both8 (a b : ZMod 8) (j : ℕ) (twice : Bool) :=
  if twice then short8 a b j * short8 (a^2-2*b) (b^2) j else short8 a b j

theorem short_eval (hp : Admissible P Q) (a : LargeAxis p) :
    (face P Q p 1 [3]:ZMod 8) = short8 P Q (slot p) := by
  have v : V P Q 3 = P^3-3*P*Q := by simp only [V];ring
  simp only [face,one_mul,pow_one,Int.cast_mul,show V P Q 1 = P by rfl]
  rw [axis8 hp a,axis8 (powerPair hp (by decide : 0<3)).1 a,v]
  push_cast
  rfl

theorem both_eval (hp : Admissible P Q) (a : LargeAxis p) (twice : Bool) :
    (twoFace P Q p [3] twice:ZMod 8) = both8 P Q (slot p) twice := by
  cases twice
  · exact short_eval hp a
  · have pos : ∀ j ∈ [3], 0 < (j:ℕ) := by simp
    simp only [twoFace,ite_true,faceDouble hp pos,Int.cast_mul,
      short_eval hp a, short_eval (doublePair hp) a,both8]
    push_cast
    rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem both_table : ∀ x y : ZMod 8, x.val%2=1 → (y.val=5 ∨ y.val=7) →
    ∀ i : Fin 29, 5 ≤ i.val → (i.val%12=5 ∨ i.val%12=7) →
      ∀ t : Bool, let z := both8 x y i.val t; z^2=1 ∧ z ≠ 1 ∧
        ¬(((i.val:ZMod 3)=1 ∧ (i.val:ZMod 8)=z) ∨
          ((i.val:ZMod 3)= -1 ∧ (i.val:ZMod 8)= -z)) := by
  decide +kernel

#print axioms both_table
end Granville
