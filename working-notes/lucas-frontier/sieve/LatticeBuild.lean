import LatticeTrace
import LatticeReal
import LatticePair
import LatticeBridge

/-! Realize the comparison in an arbitrary real power basis, starting
with a coprime factor of a square. Ian Doxsee used Astra 6.3 extensively. -/
noncomputable section
namespace LatticeTrace
open Module Matrix LatticeIdeal FirstPrimes.LatticeDigit
variable {F A k R : Type} [CommRing F] [CommRing A] [CommRing k] [CommRing R]
variable (E : Extension F A) {C : Coordinates k R} (T : C.Lift A)
variable {L : F →ₗ[ℤ] ℤ} {W : R}

theorem dual_up [CharP R 2] {m Y : F}
    (rep : ∀ x : A, C.L (W*T.π x) = (L (E.tr x) : ZMod 2))
    (hy : ∀ x, L (Y*x) ≡ L (m*x^2) [ZMOD 2]) (x : R) :
    C.L (W*T.π (E.i Y)*x) = C.L (W*T.π (E.i m)*x^2) := by
  obtain ⟨z,rfl⟩ := T.onto x
  have sq : T.π (E.i ((E.tr z)^2)) = T.π (E.i (E.tr (z^2))) := by
    rw [map_pow E.i,E.trace,E.trace,map_pow E.bar,map_pow T.π,map_add T.π,
      map_add T.π,map_pow T.π,map_pow T.π,add_sq,
      show (2:R) = 0 by simpa using CharP.cast_eq_zero R 2,zero_mul,zero_mul,add_zero]
  have e := (ZMod.intCast_eq_intCast_iff _ _ 2).mpr
    (show L (Y*E.tr z) ≡ L (m*(E.tr z)^2) [ZMOD ((2:ℕ):ℤ)] by
      simpa using hy (E.tr z))
  have r (b : F) : (L b : ZMod 2) = C.L (W*(T.π E.η * T.π (E.i b))) := by
    rw [← map_mul T.π,rep,E.trace_one]
  rw [mul_assoc,← map_mul T.π,rep,E.scale,e,mul_assoc,← map_pow T.π,← map_mul T.π,
    rep,E.scale,r,r, map_mul E.i,map_mul E.i,map_mul T.π,map_mul T.π,sq]

variable [IsDomain F] [CharP R 2] {p : PowerBasis ℤ F} (D : LatticeReal.Places p)

theorem build {a d y m : F} (ha : a ≠ 0) (sq : a*d=y^2) (co : IsCoprime a d)
    (hm : a=1+2*m) (pos : ∀ i, 0 < D.σ i a)
    (perf : Function.Bijective (B L))
    (rep : ∀ x : A, C.L (W*T.π x) = (L (E.tr x) : ZMod 2)) :
    Nonempty (C.Comparison T W (T.π (E.i m)) E.η) := by
  obtain ⟨c,b,t,inc,odd⟩ := bases p.basis ha y hm
  obtain ⟨Y,hy⟩ := dual L perf c m
  have ub := gram_B_unit L perf c
  have uh := gram_H_unit L perf ha sq co b
  obtain ⟨det,n,bn,hn⟩ := LatticeReal.compare D L pos c (fun j => (b j:F))
    (fun i j => divprod sq (b i) (b j)) (fun i j => divprod_spec sq (b i) (b j))
    (gram (B L) c) (gram (H L ha sq) b) (fun _ _ => rfl) (fun _ _ => rfl) ub uh
  let f : A →+ ZMod 8 := (Int.castRingHom (ZMod 8)).toAddMonoidHom.comp
    (L.toAddMonoidHom.comp E.tr)
  refine ⟨⟨p.dim,gram (B L) c,gram (H L ha sq) b,c.equivFun Y,n,
    gram_sym _ _ (B_symm L),gram_sym _ _ (H_symm L ha sq),ub,det,bn,hn,
    pair L ha sq hm c b t inc odd,diag L ha sq hm c b t inc odd Y hy,
    E.i Y, f, dual_up E T rep hy, ?_, ?_⟩⟩
  · intro x
    rw [rep]
    change (ZMod.castHom (show 2 ∣ 8 by decide) (ZMod 2)) ((L (E.tr x) : ℤ) : ZMod 8) = _
    rw [map_intCast]
  · rw [gram_norm,← map_pow E.i, mul_assoc,two_mul]
    change ((L (E.tr (E.η*E.i (Y^2) + E.η*E.i (Y^2)))) : ZMod 8) = _
    rw [map_add,E.trace_one,map_add,Int.cast_add,two_mul]

end LatticeTrace
#print axioms LatticeTrace.build
