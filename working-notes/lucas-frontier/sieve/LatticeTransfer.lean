import LatticeDigit

/-! One implication from characteristic vectors and a signature comparison
to the vanishing test in lattice-digit.md. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.LatticeDigit
open Finset

variable {k R A : Type} [CommRing k] [CommRing R] [CharP R 2] [CommRing A]

/-- Coordinates for k[S]/(S^(2b)-1). The probe is d S^(-j).
The two probe evaluations are just extraction of a coefficient.
The presentation does not depend on a lattice, a test unit or a Lucas sequence. -/
structure Coordinates (k R : Type) [CommRing k] [CommRing R] where
  b : ℕ
  S : R
  f : k →+* R
  coeff : R → ℕ → k
  tr : k →+ ZMod 2
  L : R →+ ZMod 2
  D : Euler R
  probe : ℕ → k → R
  perfect : ∀ a, (∀ d, tr (a*d) = 0) → a = 0
  frob : ∀ a, tr (a^2) = tr a
  surj : ∀ d : k, ∃ a, a^2 = d
  inj : ∀ a d : k, a^2 = d^2 → a = d
  read : ∀ a j, j < b+b → ∀ d, L (a*probe j d) = tr (coeff a j*d)
  readSq : ∀ a j, j < b → ∀ d, L (a*(probe j d)^2) = tr (coeff a (2*j)*d^2)
  wrap : ∀ j, j < b → ∀ d, (probe (b+j) d)^2 = (probe j d)^2
  expand : ∀ a, a = ∑ j ∈ range (b+b), f (coeff a j)*S^j
  constant : ∀ a, D.d (f a) = 0
  variableS : D.d S = S

namespace Coordinates
variable (C : Coordinates k R)

theorem projection (a : R) :
    a + C.D.d a = ∑ j ∈ range C.b, C.f (C.coeff a (2*j))*C.S^(2*j) := by
  let t (j : ℕ) := C.f (C.coeff a j)*C.S^j
  have pair (n : ℕ) : (∑ j ∈ range (n+n), t j) +
      C.D.d (∑ j ∈ range (n+n), t j) = ∑ j ∈ range n, t (2*j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have even : C.D.d (t (2*n)) = 0 := by
        unfold t
        rw [C.D.prod, C.constant, mul_comm 2 n, pow_mul, C.D.square, zero_mul, mul_zero,
          add_zero]
      have odd : C.D.d (t (2*n+1)) = t (2*n+1) := by
        have p : t (2*n+1) = C.f (C.coeff a (2*n+1)) * ((C.S^n)^2*C.S) := by
          unfold t
          rw [pow_succ, ← pow_mul, mul_comm n 2]
        rw [p, C.D.prod, C.constant, C.D.prod, C.D.square, C.variableS,
          zero_mul, zero_mul, zero_add, zero_add]
      rw [show n.succ+n.succ = (n+n+1)+1 by omega, sum_range_succ, sum_range_succ,
        map_add, map_add, show n+n = 2*n by omega, odd, even, add_zero, sum_range_succ]
      rw [show n+n = 2*n by omega] at ih
      linear_combination ih + CharTwo.add_self_eq_zero (t (2*n+1))
  have e : ∑ j ∈ range (C.b+C.b), t j = a := (C.expand a).symm
  have h := pair C.b
  rw [e] at h
  exact h


/-- Recover a half-vector from a duality equation by testing monomials. -/
theorem recover {W y m : R} (hw : IsUnit W)
    (dual : ∀ a, C.L (W*y*a) = C.L (W*m*a^2)) :
    ∃ u : R, y = (1+C.S^C.b)*u ∧ (W*u)^2 = W*m+C.D.d (W*m) := by
  have co (j : ℕ) (hj : j < C.b) :
      C.coeff (W*y) (C.b+j) = C.coeff (W*y) j ∧
      (C.coeff (W*y) j)^2 = C.coeff (W*m) (2*j) := by
    have e : (C.coeff (W*y) j)^2 = C.coeff (W*m) (2*j) := by
      apply adjoint C.tr C.perfect C.frob C.surj
      intro d
      rw [← C.read _ _ (by omega), dual, C.readSq _ _ hj]
    refine ⟨C.inj _ _ ?_, e⟩
    rw [e]
    apply adjoint C.tr C.perfect C.frob C.surj
    intro d
    rw [← C.read _ _ (by omega), dual, C.wrap _ hj, C.readSq _ _ hj]
  obtain ⟨z,hz,he⟩ := decompose C.f C.S C.b (C.coeff (W*y)) (C.coeff (W*m))
    (fun j h => (co j h).1) (fun j h => (co j h).2)
  obtain ⟨u,hu⟩ := (hw.dvd : W ∣ z)
  refine ⟨u, hw.mul_right_inj.mp ?_, ?_⟩
  · rw [← C.expand] at hz
    rw [hz, hu]
    ring
  · rw [← hu, he, C.projection]

/-- A dyadic realization. The lift of S^b must square to −1 before reduction. -/
structure Lift (C : Coordinates k R) (A : Type) [CommRing A] where
  π : A →+* R
  I : A
  sq : I^2 = -1
  red : π I = C.S^C.b
  onto : Function.Surjective π
  kernel : ∀ a, π a = 0 → ∃ v, a = 2*v

/-- The same interface covers two lattice arguments. For characteristic
vectors take m=1. For the rank-one comparison take x of relative trace one and put the
ratio digit in m. -/
def NormTest (T : Lift C A) (W m : R) (x : A) : Prop :=
  ∃ (y : A) (F : A →+ ZMod 8),
    (∀ a, C.L (W*T.π y*a) = C.L (W*m*a^2)) ∧
    (∀ a, (ZMod.castHom (show 2 ∣ 8 by decide) (ZMod 2)) (F a) = C.L (W*T.π a)) ∧
    F (2*x*y^2) = 0

theorem evaluate (T : Lift C A) {W m : R} {x : A}
    (hw : IsUnit W) (h : C.NormTest T W m x) :
    ∃ u, (W*u)^2 = W*m+C.D.d (W*m) ∧ C.L (W*(T.π x*C.S^C.b*u^2)) = 0 := by
  obtain ⟨y,F,dual,red,hsig⟩ := h
  obtain ⟨u,hy,hu⟩ := C.recover hw dual
  obtain ⟨z,rfl⟩ := T.onto u
  obtain ⟨v,hv⟩ := T.kernel (y-(1+T.I)*z) (by
    rw [map_sub, map_mul, map_add, map_one, T.red, hy, sub_self])
  have eq : y = (1+T.I)*z+2*v := by rw [← hv]; ring
  have hbit := top_bit T.sq eq F hsig
  rw [red, map_mul T.π, map_mul T.π, map_pow T.π, T.red] at hbit
  exact ⟨_,hu,hbit⟩

/-- The unknown trace multiplier W disappears. No division by the
coefficient m or the input x is made. -/
theorem transfer (T : Lift C A) {W m V g : R} {x : A}
    (hw : IsUnit W) (hv : IsUnit V) (hg : C.D.d V = V*g)
    (h : C.NormTest T W m x) (h' : C.NormTest T (W*V) m x) :
    C.L (T.π x*C.S^C.b*m*g) = 0 := by
  obtain ⟨u,hu,hu'⟩ := C.evaluate T hw h
  obtain ⟨v,hv₁,hv₂⟩ := C.evaluate T (hw.mul hv) h'
  exact cancel C.D C.L hw hv hu hv₁ hg hu' hv₂

end Coordinates
end FirstPrimes.LatticeDigit

#print axioms FirstPrimes.LatticeDigit.Coordinates.recover
#print axioms FirstPrimes.LatticeDigit.Coordinates.evaluate
#print axioms FirstPrimes.LatticeDigit.Coordinates.transfer
