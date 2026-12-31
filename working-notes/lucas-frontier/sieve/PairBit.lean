import TransferRows

/-! Two conjugates can have the same sign at every real place without
being totally positive. Their product is positive, and comparison with
a square removes the common digit. Ian Doxsee used Astra 6.3 extensively. -/
noncomputable section
namespace LatticeTrace
open LatticeIdeal FirstPrimes FirstPrimes.LatticeDigit FirstPrimes.SplitLucas
variable {F A k R : Type} [CommRing F] [CommRing A] [CommRing k] [CommRing R]
    [IsDomain F] [CharP R 2] [Finite R]
    (E : Extension F A) {C : Coordinates k R} (U : C.Lift A)
    {p : PowerBasis ℤ F} (D : LatticeReal.Places p)

theorem unitary_bit {a m d y : F}
    (eq : a = 1+2*m) (pos : ∀ j, 0 < D.σ j a) (sq : a*d=y^2) (cop : IsCoprime a d)
    {v : F} (hv : IsUnit v)
    {g : R} (hg : C.D.d (U.π (E.i v)) = U.π (E.i v)*g) :
    C.L (U.π E.η*C.S^C.b*U.π (E.i m)*g) = 0 := by
  have ne : a ≠ 0 := by
    intro h
    have e := pos ⟨0,p.dim_pos⟩
    rw [h,map_zero] at e
    exact lt_irrefl _ e
  have perf := perfect_top p
  obtain ⟨W,hW,rep⟩ := multiplier E U p.basis perf
  obtain ⟨h⟩ := build E U D ne sq cop eq pos perf rep
  have perf' := B_unit_twist (top p) perf hv
  have rep' (x : A) : C.L (W*U.π (E.i v)*U.π x) =
      (((top p).comp (LinearMap.mul ℤ F v)) (E.tr x) : ZMod 2) := by
    rw [mul_assoc,← map_mul U.π,rep,E.scale]
    rfl
  obtain ⟨h'⟩ := build E U D ne sq cop eq pos perf' rep'
  exact C.transfer U hW ((hv.map E.i).map U.π) hg
    (Coordinates.comparison_test h) (Coordinates.comparison_test h')

def good (D : LatticeReal.Places p) (a b : F) : Prop :=
  (∀ j, 0 < D.σ j (a*b)) ∧ ∃ d y : F, a*b*d=y^2 ∧ IsCoprime (a*b) d

theorem pair_bit {w r x z : F} (odd : w^2 = 1+2*r)
    (pair : good D (w+2*x) (w+2*z))
    {v : F} (hv : IsUnit v)
    {g : R} (hg : C.D.d (U.π (E.i v)) = U.π (E.i v)*g) :
    C.L (U.π E.η*C.S^C.b*(U.π (E.i (w*x))-U.π (E.i (w*z)))*g) = 0 := by
  obtain ⟨pos,d,y,sq,cop⟩ := pair
  have pos' (j) : 0 < D.σ j ((w+2*z)*(w+2*z)) := by
    rw [map_mul,← pow_two]
    have t := pos j
    rw [map_mul] at t
    exact sq_pos_of_ne_zero (right_ne_zero_of_mul t.ne')
  let m (b : F) := r + w*b + w*z + 2*(b*z)
  have eq (b : F) : (w+2*b)*(w+2*z) = 1+2*m b := by
    unfold m
    linear_combination odd
  have one := unitary_bit E U D (eq x) pos sq cop hv hg
  have two := unitary_bit E U D (eq z) pos' (d:=1) (y:=w+2*z)
    (by rw [mul_one,pow_two]) (by exact isCoprime_one_right) hv hg
  have e : U.π (E.i (m x))-U.π (E.i (m z)) = U.π (E.i (w*x))-U.π (E.i (w*z)) := by
    simp only [m,map_add,map_mul,map_ofNat,show (2:R) = 0 by
      simpa using CharP.cast_eq_zero R 2]
    ring
  rw [← e,mul_sub,sub_mul,map_sub,one,two,sub_zero]

end LatticeTrace
#print axioms LatticeTrace.pair_bit
