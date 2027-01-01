import BranchOverlap
namespace Granville.TraceScreen
def sign (p a j : ℕ) : ℕ :=
  let z := 3 * (2*j*a % p)
  if p < z ∧ z < 2*p then 1 else 0

def traceBit (p i : ℕ) : ℕ := if i%3 = 3 - p%3 then 1 else 0

structure Test where
  p : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

def pack (r u v w : ℕ) : ℕ :=
  (r ^^^ u) + 2*(r ^^^ v) + 4*(r ^^^ w)

def toggle (t : Test) (j : ℕ) : ℕ :=
  pack (sign t.p 1 j) (sign t.p t.a j) (sign t.p t.b j) (sign t.p t.c j)

def walk (t : Test) (j x : ℕ) : ℕ → ℕ
| 0 => x
| n+1 => walk t (j+1) (x ^^^ toggle t (j+1)) n

def scan (t : Test) (j x : ℕ) : ℕ → Bool
| 0 => x != 0
| n+1 => (x != 0) && scan t (j+1) (x ^^^ toggle t (j+1)) n

theorem sound (t : Test) (j x n : ℕ) (ok : scan t j x n = true) :
    ∀ k ≤ n, walk t j x k ≠ 0 := by
  induction n generalizing j x with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    simpa [this,walk,scan] using ok
  | succ n ih =>
    simp only [scan,Bool.and_eq_true,bne_iff_ne] at ok
    rintro (_|k) hk
    · exact ok.1
    · exact ih _ _ ok.2 k (by omega)

def start (p i j k : ℕ) := pack (traceBit p 1) (traceBit p i)
    (traceBit p j) (traceBit p k)

def passed (p a b c i j k : ℕ) : Bool :=
  a*i%p == 1 && b*j%p == 1 && c*k%p == 1 &&
    scan ⟨p,a,b,c⟩ 0 (start p i j k) (p/2)

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
theorem seven :
    passed 73 36 2 9 71 37 65 = true ∧
    passed 89 8 3 44 78 30 87 = true ∧
    passed 127 11 37 12 104 103 53 = true ∧
    passed 257 22 6 45 222 43 40 = true ∧
    passed 337 168 166 1 335 67 1 = true ∧
    passed 1009 502 504 10 605 1007 101 = true ∧
    passed 1021 43 171 170 95 818 1015 = true := by
  decide +kernel
#print axioms sound
#print axioms seven
end Granville.TraceScreen
