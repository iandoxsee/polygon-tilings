import Mathlib.Data.Nat.Basic

/- The finite contradiction in the seven-fraction test. No native_decide.
The arithmetic reduction to these bits is in seven.md. -/
namespace SevenFractions

-- (p mod 48, cutoff mod 24, cutoff above p/4, complementary orientation)
def base (c b : Nat) : Nat → Nat
| 0 => 0
| k+1 => base c b k + c*(k+1)/b

def bit (p k z a b : Nat) : Nat :=
  let c := ((b + 24 - a)*p) % (2*b)
  let j := p % b
  let extra := if a = 4 ∧ z = 1 then
    (k+b-j)/b + (p+4*b-4*j)/(4*b)
    else 0
  (base c b k + extra) % 2

def required (p a b : Nat) : Nat :=
  if a = 1 then 0 else if a = 2 then 1 else
    if p % 4 = b then 1 else 0

def agrees (p k z e a b : Nat) : Bool :=
  (bit p k z a b + e*bit p (p/2) 1 a b) % 2 == required p a b

def passes (p k z e : Nat) : Bool :=
  let test := agrees p k z e
  test 1 2 && test 1 4 && test 1 6 && test 1 12 &&
    test 2 1 && test 4 1 && test 4 3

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

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3500000 in
theorem table : allLT (fun p =>
    if p % 2 == 0 || p % 3 == 0 then true else
    allLT (fun k => allLT (fun z => allLT (fun e => !passes p k z e) 2) 2) 24) 48 = true := by
  decide +kernel

theorem exclusion (p k z e : Nat) (hp : p < 48) (h2 : p%2 ≠ 0)
    (h3 : p%3 ≠ 0) (hk : k<24) (hz : z<2) (he : e<2) :
    passes p k z e = false := by
  have h := spec _ _ table p hp
  simp only [beq_iff_eq, Bool.or_eq_true, h2, h3, or_self, if_false] at h
  have bad := spec _ _ (spec _ _ (spec _ _ h k hk) z hz) e he
  simpa using bad

#print axioms exclusion
end SevenFractions
