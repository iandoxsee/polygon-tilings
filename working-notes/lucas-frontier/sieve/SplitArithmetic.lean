import LatticeBuild
import SplitFixed
import Mathlib.Analysis.Complex.Basic

/-! From a Lucas failure to the two integral matrices. The half-factor
is used directly, without taking a ratio. Ian Doxsee used Astra 6.3 extensively. -/
noncomputable section
namespace LatticeTrace
open LatticeIdeal FirstPrimes FirstPrimes.LatticeDigit FirstPrimes.SplitLucas
variable {F A k R : Type} [CommRing F] [CommRing A] [CommRing k] [CommRing R]
    {P Q : ℤ} {n : ℕ}

def extOf (i : F →+* A) (inj : Function.Injective i) (bar : A →+* A)
    (inv : Function.Involutive bar)
    (fixed : ∀ x : A, bar x = x ↔ ∃ a : F, i a = x)
    (η : A) (one : η + bar η = 1) : Extension F A := by
  have t (x : A) : ∃ y : F, i y = x + bar x :=
    (fixed _).mp (by rw [map_add,inv x,add_comm])
  choose f hf using t
  exact ⟨i,inj,bar,(fun z => (fixed _).mpr ⟨z,rfl⟩),
    ⟨⟨f,inj (by rw [hf,map_zero,map_zero,add_zero])⟩,
      fun x y => inj (by rw [hf,map_add i,hf,hf,map_add bar]; ring)⟩,hf,η,one⟩

variable (E : Extension F A) {C : Coordinates k R} (U : C.Lift A)
    {p : PowerBasis ℤ F} (D : LatticeReal.Places p)

theorem abs_one {z : ℂ} (h : z^n = 1) (hn : 0 < n) : ‖z‖ = 1 := by
  have e : ‖z‖^n = 1 := by rw [← norm_pow,h,norm_one]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp (by rw [e,one_pow])

theorem positive {a : F} {v Z : A} (hp : 0 < P) (hd : 4*Q < P^2)
    (re : 0 ≤ Q) (hn : 0 < n) (hv : v^2 = (Q:A)) (hz : IsPrimitiveRoot (Z^2) n)
    (ha : E.i a = (P:A)+v*(Z+E.bar Z))
    (ext : ∀ j, ∃ τ : A →+* ℂ, ∀ x, τ (E.i x) = (D.σ j x : ℂ))
    (j : Fin p.dim) : 0 < D.σ j a := by
  obtain ⟨τ,hτ⟩ := ext j
  have vz : (τ v)^2 = (Q:ℂ) := by rw [← map_pow, hv, map_intCast]
  have sq : ‖τ v‖^2 = (Q:ℝ) := by
    rw [← norm_pow,vz,show (Q:ℂ) = ((Q:ℝ):ℂ) by simp,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by exact_mod_cast re)]
  have b : ‖τ v‖*2 < (P:ℝ) := by
    have h : 4*(Q:ℝ) < (P:ℝ)^2 := by exact_mod_cast hd
    have : (0:ℝ) < P := by exact_mod_cast hp
    nlinarith
  have norm (z : A) (h : (z^2)^n = 1) : ‖τ z‖ = 1 :=
    abs_one (n:=2*n) (by rw [pow_mul,← map_pow,← map_pow,h,map_one]) (by omega)
  have z := norm Z hz.pow_eq_one
  have w := norm (E.bar Z) (by rw [← map_pow,← map_pow,hz.pow_eq_one,map_one])
  have e : ((D.σ j a - (P:ℝ) : ℝ):ℂ) = τ v * (τ Z + τ (E.bar Z)) := by
    rw [Complex.ofReal_sub,← hτ,ha,map_add,map_mul,map_add,map_intCast,
      Complex.ofReal_intCast,add_sub_cancel_left]
  have lt : ‖((D.σ j a - (P:ℝ) : ℝ):ℂ)‖ < (P:ℝ) := by
    rw [e,norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (by rw [z,w]; norm_num : ‖τ Z‖ + ‖τ (E.bar Z)‖ ≤ 2))
      (norm_nonneg _)) b
  rw [Complex.norm_real,Real.norm_eq_abs,abs_lt] at lt
  linarith

variable [IsDomain F] [IsDomain A] [CharZero A] [CharP R 2] [Finite R]

/-- A single positive half-factor gives a zero bit for each real unit.
This holds before any choice of index pattern or cyclotomic level. -/
theorem bit {Z c : A} {r : ℤ} (co : P.gcd Q = 1) (hp : 0 < P)
    (hd : 4*Q < P^2) (hq : 4 ∣ Q) (re : 0 ≤ Q) (hn : 3 < n)
    (fail : ¬Witness P Q n) (pr : P = 1+2*r)
    (inv : Function.Involutive E.bar)
    (fixed : ∀ x, E.bar x = x ↔ ∃ a, E.i a = x)
    (ext : ∀ j, ∃ τ : A →+* ℂ, ∀ x, τ (E.i x) = (D.σ j x : ℂ))
    (hc : (2*c)^2 = (Q:A)) (fc : E.bar c = c)
    (hw : E.bar Z*Z = 1) (hz : IsPrimitiveRoot (Z^2) n)
    {v : F} (hv : IsUnit v)
    {g : R} (hg : C.D.d (U.π (E.i v)) = U.π (E.i v)*g) :
    C.L (U.π E.η*C.S^C.b*U.π (E.i ((r:F)+E.tr (c*Z)))*g) = 0 := by
  let m : F := (r:F)+E.tr (c*Z)
  let a : F := 1+2*m
  have ha : E.i a = (P:A)+(2*c)*(Z+E.bar Z) := by
    unfold a m
    rw [map_add,map_one,map_mul,map_ofNat,map_add,map_intCast,E.trace,map_mul E.bar,fc,pr]
    push_cast
    ring
  have pos := positive E D hp hd re (by omega : 0 < n) hc hz ha ext
  have ne : a ≠ 0 := by
    intro h
    have e := pos ⟨0,p.dim_pos⟩
    rw [h,map_zero] at e
    exact lt_irrefl _ e
  obtain ⟨d,y,sq,cop⟩ := SplitProduct.failure_fixed E.i E.inj E.bar inv fixed co hp.ne' hd hq
    hn fail hc ((mul_comm _ _).trans hw) hz ha
  have perf := perfect_top p
  obtain ⟨W,hW,rep⟩ := multiplier E U p.basis perf
  obtain ⟨h⟩ := build E U D ne sq cop (show a = 1+2*m from rfl) pos perf rep
  have perf' := B_unit_twist (top p) perf hv
  have rep' (x : A) : C.L (W*U.π (E.i v)*U.π x) =
      (((top p).comp (LinearMap.mul ℤ F v)) (E.tr x) : ZMod 2) := by
    rw [mul_assoc,← map_mul U.π,rep,E.scale]
    rfl
  obtain ⟨h'⟩ := build E U D ne sq cop (show a = 1+2*m from rfl) pos perf' rep'
  exact C.transfer U hW ((hv.map E.i).map U.π) hg
    (Coordinates.comparison_test h) (Coordinates.comparison_test h')

end LatticeTrace
#print axioms LatticeTrace.bit
