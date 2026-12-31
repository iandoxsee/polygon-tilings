import LatticeLift
import LatticeTransfer

/-! From trace lattices with bases identified modulo two to the middle-coefficient test.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.LatticeDigit.Coordinates
open Matrix LatticeCompare FirstPrimes.Inertia FirstPrimes.Shear
variable {k R A : Type} [CommRing k] [CommRing R] [CommRing A]
variable (C : Coordinates k R) (T : C.Lift A)

/-- A realization by a pair of integral trace lattices. α lifts an element
of relative trace one. The norm evaluation is modulo eight after doubling.
Only the diagonal and pairings need to be compared. -/
structure Comparison (W m : R) (α : A) where
  d : ℕ
  B : Matrix (Fin d) (Fin d) ℤ
  H : Matrix (Fin d) (Fin d) ℤ
  y : Fin d → ℤ
  n : ℕ
  symB : Bᵀ = B
  symH : Hᵀ = H
  unitB : IsUnit B.det
  detH : H.det = B.det
  inertiaB : Cert B n
  inertiaH : Cert H n
  pair : ∀ i j, B i j ≡ H i j [ZMOD 2]
  diag : ∀ i, B i i + 2 * (B *ᵥ y) i ≡ H i i [ZMOD 4]
  Y : A
  F : A →+ ZMod 8
  dual : ∀ a, C.L (W*T.π Y*a) = C.L (W*m*a^2)
  red : ∀ a, (ZMod.castHom (show 2 ∣ 8 by decide) (ZMod 2)) (F a) = C.L (W*T.π a)
  norm : F (2*α*Y^2) = 2*↑((B *ᵥ y) ⬝ᵥ y)

variable {C T} {W m V g b : R} {α : A}

theorem comparison_test (P : C.Comparison T W m α) : C.NormTest T W m α := by
  refine ⟨P.Y,P.F,P.dual,P.red,?_⟩
  have h := LatticeCompare.compare P.B P.H P.y P.symB P.symH P.unitB P.detH
    P.inertiaB P.inertiaH P.pair P.diag
  obtain ⟨s,hs⟩ := Int.dvd_of_emod_eq_zero h
  rw [P.norm, hs, Int.cast_mul, Int.cast_ofNat, ← mul_assoc,
    show (2:ZMod 8)*4 = 0 from rfl, zero_mul]

/-- Descend from the real ratio digit to one summand in the full field.
The two lifts need only have the indicated mod-two relation. -/
theorem remove_trace (bar : R →+* R) (inv : ∀ a, C.L (bar a) = C.L a)
    (fixed : bar (C.S^C.b*g) = C.S^C.b*g)
    (one : T.π α + bar (T.π α) = 1)
    (tr : m = b + bar b)
    (h : C.L (T.π α*C.S^C.b*m*g) = 0) :
    C.L (b*C.S^C.b*g) = 0 := by
  rw [tr, show T.π α*C.S^C.b*(b+bar b)*g =
    T.π α*b*(C.S^C.b*g) + T.π α*bar b*(C.S^C.b*g) by ring, map_add] at h
  have e := inv (bar (T.π α)*b*(C.S^C.b*g))
  have hα : bar (bar (T.π α)) = T.π α := by
    have t := congrArg bar one
    rw [map_add, map_one] at t
    exact add_left_cancel (t.trans ((add_comm _ _).trans one).symm)
  rw [map_mul bar, map_mul bar, hα, fixed] at e
  rw [e, ← map_add, ← add_mul, ← add_mul, one, one_mul, ← mul_assoc] at h
  exact h

theorem matrix_digit [CharP R 2] (bar : R →+* R) (inv : ∀ a, C.L (bar a) = C.L a)
    (fixed : bar (C.S^C.b*g) = C.S^C.b*g)
    (one : T.π α + bar (T.π α) = 1)
    (hw : IsUnit W) (hv : IsUnit V) (hg : C.D.d V = V*g)
    (P : C.Comparison T W (b+bar b) α)
    (Q : C.Comparison T (W*V) (b+bar b) α) :
    C.L (b*C.S^C.b*g) = 0 :=
  remove_trace bar inv fixed one rfl
    (C.transfer T hw hv hg (comparison_test P) (comparison_test Q))

end FirstPrimes.LatticeDigit.Coordinates
#print axioms FirstPrimes.LatticeDigit.Coordinates.matrix_digit
