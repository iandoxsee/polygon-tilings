import TraceScreen

namespace Granville.SharedMask
open Granville.TraceScreen

/-- The three nonconstant linear forms on masks modulo constants. -/
def forms (w : Bool × Bool × Bool) :=
  (w.1 ^^ w.2.1, w.1 ^^ w.2.2, w.2.1 ^^ w.2.2)

/-- The leading mask equations from the three curves, for infinity,
positive one, negative one and either even center respectively. -/
theorem deep (w : Bool × Bool × Bool) (h :
    let (a,b,c) := forms w
    (a = false ∧ c = false) ∨ (b = false ∧ c = false ∧ a = false) ∨
    (a = false ∧ b = false) ∨ (c = false ∧ a = false)) :
    w.1 = w.2.1 ∧ w.1 = w.2.2 := by
  obtain ⟨_|_, _|_, _|_⟩ := w <;> revert h <;> decide

/-- The positive center needs all three rows. -/
theorem shallow (w : Bool × Bool × Bool) :
    let (a,b,c) := forms w
    ¬ ((b = false ∧ c = true ∧ a = false) ∨ (a = true ∧ a = false ∧ b = false)) := by
  obtain ⟨_|_, _|_, _|_⟩ := w <;> decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem screen : passed 307 26 64 76 248 24 101 = true := by decide +kernel

#print axioms deep
#print axioms shallow
#print axioms screen
end Granville.SharedMask
