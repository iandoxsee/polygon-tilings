import FilteredBands
namespace FirstPrimes.Bands.Filtered.Small
open Finset

def mask (x : ℕ) : Bit := if x%3=0 then 0 else 1
def tests : List Test :=
  [⟨1,5,16,7⟩,⟨2,3,17,1⟩,⟨1,10,1,12⟩,⟨1,3,4,5⟩,
   ⟨1,6,13,8⟩,⟨1,2,1,0⟩,⟨3,4,21,6⟩]
def bias : Test := ⟨1,1,4,1⟩
def target (t : Test) : Bit := if t.b=5 ∨ t.b=6 then 0 else 1

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
theorem check : ∀ A B : Fin 44,
    ¬ (negBit mask 29 A + negBit mask 29 B = 1 ∧
    ∀ t ∈ tests, raw mask 3 29 2 A B t + raw mask 3 29 2 A B bias = target t) := by
  decide +kernel

theorem excluded (A B : ℕ) (ha : 2*A<3*29) (hb : 2*B<3*29) :
    ¬ Fits mask 3 29 2 A B bias tests target 1 :=
  check ⟨A,by omega⟩ ⟨B,by omega⟩

#print axioms excluded

-- A second encoding of the same finite obstruction, using the original
-- projected signs. The odd representative of 1/3 modulo 29 is 39.
def oddRep (r : ℕ) := if r%2=1 then r else r+29
def word (d r A : ℕ) : Bit :=
  ∑ i ∈ range A, mask (i+1) *
    ((((oddRep d * oddRep r * (i+1))/29:ℕ):Bit) + (((oddRep d * (i+1))/29:ℕ):Bit))
def rhs (r : ℕ) : Bit :=
  (if 2*(r^27%29)>29 then 1 else 0) + (if r^14%29=28 then 1 else 0)

theorem direct : ∀ A B : Fin 44, ¬ ∀ r : Fin 29, r.val ≠ 0 →
    word 10 r A + word 2 r B = rhs r := by
  decide +kernel

#print axioms direct
end FirstPrimes.Bands.Filtered.Small
