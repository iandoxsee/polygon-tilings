import Std

/- Sign masks for the simultaneous triangle argument.
   A cell is n/504 < t < (n+1)/504. -/
namespace TwoTriangles

def mask (n : Nat) (l : List Nat) : Bool :=
  (l.map fun j => j*n/504).sum % 2 == 1

def left (n : Nat) := mask n [3,6,7,9,14,18]
def right (n : Nat) := mask n [3,7,8,9,14,18,24]

-- The folded distance at the midpoint, in units of 1/1008.
def mid (n j : Nat) :=
  let r := (j*(2*n+1))%1008
  min r (1008-r)

-- Enclose the folded distances for the entire cell.
def below (n j : Nat) := decide (mid n j + j ≤ 168)
def above (n j : Nat) := decide (mid n j ≥ 168 + j)
def opposite (n j : Nat) :=
  (below n j && above n 4) || (above n j && below n 4)

def commonFour (n : Nat) := above n 1 && above n 2 && above n 4 &&
  decide (mid n 1 + 5 ≤ mid n 4) && decide (mid n 2 + 6 ≤ mid n 4)

def good (n : Nat) :=
  ((!left n || opposite n 1) && (!right n || opposite n 2)) ||
    (left n && right n && commonFour n)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cells : ∀ n : Fin 252, good n = true := by decide

theorem cancel (n : Nat) (hn : n < 252) (a b h : Bool)
    (ha : opposite n 1 = true → a = false)
    (hb : opposite n 2 = true → b = false)
    (hc : commonFour n = true → a = h ∧ b = h) :
    ((left n && a) ^^ (right n && b)) = false := by
  have e : good n = true := cells ⟨n,hn⟩
  simp only [good, Bool.or_eq_true, Bool.and_eq_true] at e
  rcases e with ⟨h1,h2⟩|⟨⟨h1,h2⟩,h3⟩
  · rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;>
      simp_all
  · obtain ⟨rfl,rfl⟩ := hc h3
    simp [h1,h2]

#print axioms cancel
end TwoTriangles
