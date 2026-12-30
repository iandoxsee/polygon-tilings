import Init

/-! The finite p = 7 instance of equation (4) in firststrip.md.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.FirstStripSeven

def c (start step i : Nat) := (start+step*i)%7
def r (start step delta i : Nat) :=
  ((1+delta*(c start step i))*(step^5))%7
def value (start step delta cut i : Nat) :=
  ((if (c start step i)^3%7=6 then 1 else 0) +
    (if cut≤i then 1 else 0) + i + r start step delta i)%2

def hit (start step delta cut target : Nat) : Bool :=
  (List.range 7).any fun i =>
    c start step i != 0 && r start step delta i != 0 &&
    value start step delta cut i == target

set_option maxHeartbeats 2000000 in
theorem both_bits :
    ∀ a : Fin 7, ∀ d : Fin 6, ∀ s t : Bool,
      let e := if s then 1 else 6
      let u := if t then 3 else 4
      hit a.val (d.val+1) e u 0 = true ∧ hit a.val (d.val+1) e u 1 = true := by
  decide

end FirstPrimes.FirstStripSeven
#print axioms FirstPrimes.FirstStripSeven.both_bits
