import Mathlib.Data.Nat.Basic

/- Finite checks for the prime-power argument in digits.md.
All tables use kernel reduction. The deduction of the test equations
from the arithmetic comparison is outside this file. -/
namespace TwoDigits

def allLT (f : Nat → Bool) : Nat → Bool
| 0 => true
| n+1 => f n && allLT f n

theorem spec (f : Nat → Bool) (n : Nat) (h : allLT f n = true) (i : Nat) (hi : i<n) :
    f i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    rw [allLT, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq|lt
    · exact eq.symm ▸ h.1
    · exact ih h.2 lt

def base (c v : Nat) : Nat → Nat
| 0 => 0
| b+1 => base c v b + c*(b+1)/v

-- Test numerator -a, denominator v, with z indicating a second crossing.
-- The special -1/2 test may have no crossing (handled separately).
def neg (p b d a v z : Nat) : Bool :=
  let c := (a*p) % (2*v)
  let rhs := if c%v == 0 || 2*(c%v)>v then 1 else 0
  let extra := if v == 1 then b + (p+d)/a
    else (b+1)/2 + (p+2*d+3)/6
  (base c v b + b*(b+1)/2 + b/v + d/a + z*extra)%2 == rhs

def half (p b : Nat) : Bool :=
  (base (p%4) 2 b + b*(b+1)/2)%2 == 0

def first (p b d : Nat) (high : Bool) : Bool :=
  (b+d)%2 == 1 && neg p b d 2 1 0 &&
    (if high then neg p b d 1 2 0 && neg p b d 3 1 1 && neg p b d 3 2 1
     else (half p b || neg p b d 1 2 0) &&
       (neg p b d 3 1 0 || neg p b d 3 1 1) && neg p b d 3 2 0)

def row1 (p b d : Nat) : Bool :=
  (p == 1 && b == 2 && d == 5) || (p == 5 && b == 2 && d == 9) ||
  (p == 7 && b == 1 && d == 2) || (p == 11 && b == 1 && d == 6)

-- For positive tests a = 1, 2, 3, its own inverse modulo v = 3 or 4.
-- Work with p+120 and b+24 so natural subtraction never truncates.
def crossing (p b d a v i : Nat) : Nat :=
  let s := (i*p*a)%v
  (b+24-s)/v + (i*(p+120)-v*d-1-a*s)/(a*v)

def pos (p b d a v n : Nat) : Bool :=
  let c := ((2*v-a)*p)%(2*v)
  let rhs := if 2*(c%v) >= v then 1 else 0
  let extra := if n==0 then 0 else crossing p b d a v 1 +
    (if n==2 then crossing p b d a v 2 else 0)
  (base c v b + b*(b+1)/2 + extra)%2 == rhs

def second (p b d : Nat) (high : Bool) : Bool :=
  row1 p (b%4) d && neg p b d 2 3 0 &&
  (if high then pos p b d 1 3 1 && pos p b d 2 3 1
   else pos p b d 1 3 0 && (pos p b d 2 3 0 || pos p b d 2 3 1))

def row2 (p b d : Nat) : Bool :=
  (p == 1 && b == 6 && d == 5) || (p == 5 && b == 2 && d == 9)

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

theorem firstTable : allLT (fun p =>
  if p%2 == 0 || p%3 == 0 then true else
  allLT (fun b => allLT (fun d =>
    !first p b d false && (first p b d true == row1 p b d)) 12) 4) 12 = true := by
  decide +kernel

theorem secondTable : allLT (fun p => allLT (fun b => allLT (fun d =>
  !second p b d false && (second p b d true == row2 p b d)) 12) 12) 12 = true := by
  decide +kernel

theorem thirdTable : allLT (fun p => allLT (fun b => allLT (fun d =>
  !(row2 (p%12) (b%12) d && pos p b d 1 4 1 && pos p b d 3 4 2)) 12) 24) 24 = true := by
  decide +kernel

#print axioms firstTable
#print axioms secondTable
#print axioms thirdTable
-- Short tests at a power m of a small prime p.
def part (p m d l : Nat) : Nat → Nat
| 0 => 0
| j+1 => part p m d l j + (if (j+1)%p == 0 then 0 else (l*(j+1)+d)/m)

def smallBit (p m d b l : Nat) : Nat :=
  (part p m d l b + (if 2*(l%m) <= m then 1 else 0)
    + (if m > p && 2*(l%(m/p)) <= m/p then 1 else 0))%2

def constantBit (p m d b : Nat) : Bool :=
  let f := smallBit p m d b
  allLT (fun i =>
    let l := if p==2 then 2*i+1 else 2*i
    if l%p == 0 then true else f l == f (if p==2 then 1 else 2)) m

def smallCheck (p m : Nat) (ok : Nat → Bool) : Bool :=
  allLT (fun d => allLT (fun b => !constantBit p m d b || ok d) m) ((m+1)/2)

theorem smallTable :
    (smallCheck 2 4 (· == 1) && smallCheck 2 16 (· == 0) &&
     smallCheck 3 3 (· == 0) && smallCheck 3 9 (· == 4) &&
     smallCheck 5 25 (fun _ => false) && smallCheck 7 7 (fun _ => false)) = true := by
  decide +kernel

-- The remaining seven small levels. Use an upper-half inverse search.
def upper (n r : Nat) : Nat :=
  if allLT (fun j => 2*j <= n || (r*j)%n != 1) n then 0 else 1

def direct (p n last : Nat) : Bool :=
  let h := (n-1)/2
  allLT (fun k => allLT (fun e =>
    !allLT (fun i =>
      let r := 2*i+1
      if r%p == 0 then true else
      (part p n 0 r k + e * part p n 0 r h + upper n r + upper (n/p) r)%2 == 0)
      ((last+1)/2)) (if p==2 then 1 else 2)) (h+1)

theorem directTable :
    (direct 2 16 5 && direct 2 32 9 && direct 2 64 11 && direct 2 128 9 &&
     direct 3 27 13 && direct 5 25 13 && direct 5 125 33) = true := by
  decide +kernel

#print axioms smallTable
#print axioms directTable
end TwoDigits
