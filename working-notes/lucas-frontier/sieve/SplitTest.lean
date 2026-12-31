import TransferRows
/-! Subtract two matrix comparisons to cancel the constant term coming
from the first coefficient of the recurrence.
Ian Doxsee used Astra 6.3 extensively. -/
noncomputable section
namespace LatticeTrace
open LatticeRoots FirstPrimes FirstPrimes.LatticeDigit FirstPrimes.SplitLucas
open FirstPrimes.LatticeRows FirstPrimes.SplitFamilies FirstPrimes.FiniteTwo
variable {F A k R K : Type} [CommRing F] [CommRing A] [CommRing k] [CommRing R]
    [IsDomain F] [IsDomain A] [CharZero A] [CharP R 2] [Finite R]
    [Field K] [CharP K 2] {P Q r u : ℤ} {a N D₀ : ℕ} {double delta : Bool}
    {C : Coordinates k R} {p : PowerBasis ℤ F}
    (E : Extension F A) (D : LatticeReal.Places p) (U : C.Lift A) {S t : A}

attribute [local instance] period_ne
set_option maxHeartbeats 1200000 in
theorem exclude [NeZero N] (on : Odd N) (hd : D₀ = 1 ∨ D₀ = 3)
    (lo : firstIndex double ≤ 2^a*N)
    (root : ∃ z : K, IsPrimitiveRoot z (conductor N D₀))
    (co : P.gcd Q = 1) (hp : 0 < P) (disc : 4*Q < P^2)
    (hq : 4 ∣ Q) (re : 0 ≤ Q) (pr : P = 1+2*r)
    (inv : Function.Involutive E.bar)
    (fixed : ∀ x, E.bar x = x ↔ ∃ w, E.i w = x)
    (ext : ∀ j, ∃ τ : A →+* ℂ, ∀ x, τ (E.i x) = (D.σ j x : ℂ))
    (hS : IsPrimitiveRoot S (2*max 4 (2^a))) (ht : IsPrimitiveRoot t (conductor N D₀))
    (iS : E.bar S*S=1) (it : E.bar t*t=1) (red : U.π S = C.S)
    (G : Chart C K (conductor N D₀) (max 4 (2^a)) (U.π t))
    (stable : ∀ z ∈ primitiveRoots (conductor N D₀) K, ∀ x y,
      G.coeff z x = 0 → G.coeff z (x*y) = 0)
    (bar : R →+* R) (compat : ∀ x, U.π (E.bar x) = bar (U.π x))
    (linv : ∀ w, C.L (bar w) = C.L w)
    (comm : ∀ w, bar (C.D.d w) = C.D.d (bar w))
    (realI : bar (C.S^C.b) = C.S^C.b)
    (hu : Odd u) (shape : Q = parameter D₀ double u) :
    Witness P Q (2^a*N) := by
  by_contra fail
  have hn : 3 < 2^a*N :=
    lt_of_lt_of_le (by cases double <;> decide : 3 < firstIndex double) lo
  obtain ⟨om,hm,dn,_⟩ := conductor_facts on hd
  obtain ⟨c,hc,fc,row⟩ := coefficient U.π E.bar hS ht iS it on hd hu double
  rw [← shape] at hc
  exact CyclicExtraction.impossible on hd lo root
    (transfer_rows E D U on om hm dn hn co hp disc hq re pr inv fixed ext hS ht
      iS it red G stable bar compat linv comm realI hc fc row fail)

end LatticeTrace
#print axioms LatticeTrace.exclude
