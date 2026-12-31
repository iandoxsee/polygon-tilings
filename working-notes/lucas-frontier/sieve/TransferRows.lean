import SplitArithmetic
import LatticeRadical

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
theorem transfer_rows {M : ℕ} (on : Odd N) (om : Odd M) (hm : 1 < M)
    (dn : N ∣ M) (hn : 3 < 2^a*N)
    (co : P.gcd Q = 1) (hp : 0 < P) (disc : 4*Q < P^2)
    (hq : 4 ∣ Q) (re : 0 ≤ Q) (pr : P = 1+2*r)
    (inv : Function.Involutive E.bar)
    (fixed : ∀ x, E.bar x = x ↔ ∃ w, E.i w = x)
    (ext : ∀ j, ∃ τ : A →+* ℂ, ∀ x, τ (E.i x) = (D.σ j x : ℂ))
    (hS : IsPrimitiveRoot S (2*max 4 (2^a))) (ht : IsPrimitiveRoot t M)
    (iS : E.bar S*S=1) (it : E.bar t*t=1) (red : U.π S = C.S)
    (G : Chart C K M (max 4 (2^a)) (U.π t))
    (stable : ∀ z ∈ primitiveRoots M K, ∀ x y,
      G.coeff z x = 0 → G.coeff z (x*y) = 0)
    (bar : R →+* R) (compat : ∀ x, U.π (E.bar x) = bar (U.π x))
    (linv : ∀ w, C.L (bar w) = C.L w)
    (comm : ∀ w, bar (C.D.d w) = C.D.d (bar w))
    (realI : bar (C.S^C.b) = C.S^C.b)
    {c : A} (hc : (2*c)^2 = (Q:A)) (fc : E.bar c = c)
    (row : ∀ l j, U.π (c*Z S t M N l j) =
        X (U.π S) (U.π t) M N (max 4 (2^a)) double delta l j)
    (fail : ¬ Witness P Q (2^a*N)) : CyclicExtraction.Data K M N a double delta := by
  rw [red] at row
  obtain ⟨V,hV,fV,testV⟩ := test U.π E.bar hS ht iS it om hm (decide (N=1))
  obtain ⟨v,rfl⟩ := (fixed V).mp fV
  have hv : IsUnit v := by
    obtain ⟨w,hw⟩ := (hV.dvd : E.i v ∣ 1)
    have fw : E.bar w = w := hV.mul_right_inj.mp (by
      have h := congrArg E.bar hw
      rw [map_one,map_mul,E.fixed] at h
      exact h.symm.trans hw)
    obtain ⟨u',rfl⟩ := (fixed w).mp fw
    exact isUnit_of_mul_isUnit_left (y:=u')
      (by rw [show v*u' = 1 from E.inj (by rw [map_mul,map_one,← hw])]; exact isUnit_one)
  rw [red] at testV
  have cp : M.Coprime (max 4 (2^a)) := by
    rcases le_total 4 (2^a) with le|le
    · rw [max_eq_right le]
      exact (Nat.coprime_two_right.mpr om).pow_right a
    · rw [max_eq_left le]
      exact (Nat.coprime_two_right.mpr om).pow_right 2
  have hf := faithful G U stable
  obtain ⟨h₁,h₂⟩ := bins G hf om hm cp (decide (N=1))
  have ht' := period G hf
  obtain ⟨s,hs⟩ := om
  rw [hs] at ht'
  obtain ⟨huv,y,z,hy,hz,hg⟩ := test_log ⟨s,ht'⟩ h₁ h₂ testV
  let g := offset R (decide (N=1)) + y + z
  have fix : bar (C.S^C.b*g) = C.S^C.b*g := by
    have h := congrArg bar hg
    rw [comm, map_mul bar,← compat,E.fixed,hg] at h
    rw [map_mul bar, realI, show bar g = g from (huv.mul_right_inj.mp h).symm]
  have one : U.π E.η + bar (U.π E.η) = 1 := by
    rw [← compat,← map_add,E.one,map_one]
  apply LatticeRows.data G hy hz
  intro l j l' j' hl hj hl' hj'
  let m := fun b k => U.π (E.i ((r:F)+E.tr (c*Z S t M N b k)))
  have om : Odd M := ⟨s,hs⟩
  have eq (b k : ℕ) (hb : LiftRows.allowed a (max 4 (2^a)) double b)
      (hk : k.Coprime N) : C.L (U.π E.η*C.S^C.b*m b k*g) = 0 :=
    bit E U D co hp disc hq re hn fail pr inv fixed ext hc fc
      (Z_inv iS it _ _ b k) (Z_order hS ht om.pos dn on hb hk) hv hg
  apply Coordinates.remove_trace (m:=m l j - m l' j') bar linv fix one
  · unfold m
    rw [← row,← row,map_add E.i,map_add E.i,E.trace,E.trace,map_add U.π,map_add U.π,
      map_add U.π,map_add U.π,compat,compat,map_sub bar]
    ring
  · rw [mul_sub,sub_mul,map_sub,eq l j hl hj,eq l' j' hl' hj',sub_zero]

end LatticeTrace
#print axioms LatticeTrace.transfer_rows
