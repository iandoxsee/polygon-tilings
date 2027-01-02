import Geometry29
namespace Granville.Geometry29
open Finset

/-- If two permitted threshold denominators yield adjacent floors, the even
switch counts are incompatible with an eligible label at the higher floor. -/
theorem adjacent {n m H k D E : ℕ} (eligible : ℕ → Prop) [DecidablePred eligible]
    (allowed : ℕ → Prop)
    (switch : ∀ d, allowed d → H*m*d < n →
      ((range (m/d+1)).filter eligible).card % 2 = 0)
    (ok : eligible k) (dh : allowed D) (eh : allowed E)
    (dk : m/D = k) (ek : m/E+1 = k)
    (db : D^2 ≤ 64*(m*H)) (eb : E^2 ≤ 64*(m*H)) :
    n^2 ≤ 64*(H*m)^3 := by
  by_contra! hn
  have cut (d : ℕ) (b : d^2 ≤ 64*(m*H)) : H*m*d < n := by
    have lt : (H*m*d)^2 < n^2 := calc
      _ = (H*m)^2*d^2 := by ring
      _ ≤ (H*m)^2*(64*(m*H)) := Nat.mul_le_mul_left _ b
      _ = 64*(H*m)^3 := by ring
      _ < _ := hn
    nlinarith
  have x := switch D dh (cut D db)
  have y := switch E eh (cut E eb)
  rw [dk,range_add_one,filter_insert,ite_eq_left ok,card_insert_of_notMem] at x
  · rw [ek] at y
    omega
  · simp

#print axioms adjacent
end Granville.Geometry29
