import Init

/-! The finite p = 5 threshold table from firststrip.md. Every relevant
threshold is a multiple of 1/8. Test cell k at (2k+1)/16, using the two
residues of q modulo 40. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.FirstStripFive

def active (q k a i : Nat) : Bool :=
  i%2 == 1 && (80*i < 2*a*(2*k+1)) && (q*(5*i)/(2*a)%5)%2 == 0
def agrees (q k a : Nat) : Bool :=
  (((List.range (2*a)).filter (active q k a)).length%2) == (min (a%5) (5-a%5))%2

set_option maxHeartbeats 2000000 in
theorem table :
    ∀ qBit : Bool, ∀ k : Fin 8,
      let q := if qBit then 31 else 39
      [2,4,10,20].all (agrees q k.val) = true ↔ q=39 ∧ k.val=7 := by
  decide

end FirstPrimes.FirstStripFive
#print axioms FirstPrimes.FirstStripFive.table
