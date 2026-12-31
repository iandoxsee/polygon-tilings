import PairedRows
import SignFactor
import NegProduct
import HighProduct

/-! Realize the uniform pair condition at the original index for negative Q,
and at twice the index for a positive square Q. The sum and difference cases
share the same estimate at every real place.
Ian Doxsee used Astra 6.3 extensively. -/
namespace LatticeTrace
open FirstPrimes FirstPrimes.SplitLucas FirstPrimes.SplitProduct
variable {F A : Type} [CommRing F] [CommRing A]
    (E : Extension F A) {p : PowerBasis ℤ F} (D : LatticeReal.Places p)
    {w : F} {c : A} {P Q v : ℤ} {n : ℕ}

private theorem pair_pos {a b : F} {X Y : A} {q h : ℤ}
    (ext : ∀ j, ∃ τ : A →+* ℂ, ∀ x, τ (E.i x) = (D.σ j x : ℂ))
    (hn : 0 < n) (hx : IsPrimitiveRoot (X^2) n) (hy : IsPrimitiveRoot (Y^2) n)
    (hw : (E.i w)^2 = (h:A)) (hc : (2*c)^2 = (q:A)) (big : 4*|q| < h)
    (ha : E.i a = E.i w + (2*c)*(X+E.bar X) ∨ E.i a = E.i w + (2*c)*(X-E.bar X))
    (hb : E.i b = E.i w + (2*c)*(Y+E.bar Y) ∨ E.i b = E.i w + (2*c)*(Y-E.bar Y))
    (j : Fin p.dim) : 0 < D.σ j (a*b) := by
  have sqw : w^2 = (h:F) := E.inj (by rw [map_pow,hw,map_intCast])
  have bound : 4*|(q:ℝ)| < (D.σ j w)^2 := by
    rw [← map_pow,sqw,map_intCast]
    exact_mod_cast big
  have left := factor_sign E D (show 0 < 2*n by omega) hc
    (show X^(2*n)=1 by rw [pow_mul,hx.pow_eq_one]) ha ext j bound
  have right := factor_sign E D (show 0 < 2*n by omega) hc
    (show Y^(2*n)=1 by rw [pow_mul,hy.pow_eq_one]) hb ext j bound
  rw [map_mul]
  have pos := mul_pos left right
  rw [mul_mul_mul_comm,←sq (D.σ j w)] at pos
  exact pos_of_mul_pos_left pos (sq_nonneg _)

variable [IsDomain F] [IsDomain A] [CharZero A]

theorem neg_compatible
    (inv : Function.Involutive E.bar) (fixed : ∀ x, E.bar x = x ↔ ∃ a, E.i a = x)
    (ext : ∀ j, ∃ τ : A →+* ℂ, ∀ x, τ (E.i x) = (D.σ j x : ℂ))
    (co : P.gcd Q = 1) (hq : 4 ∣ Q) (neg : Q < 0) (hn : 3 < n)
    (fail : ¬Witness P Q n) (hw : (E.i w)^2 = ((P^2-4*Q:ℤ):A))
    (hc : (2*c)^2 = (Q:A)) (fc : E.bar c = -c) : Compatible E D w c n := by
  have odd := SplitReturn.odd_base (Int.isCoprime_iff_gcd_eq_one.mpr co) hq
  have hp : P ≠ 0 := by omega
  have hp2 : 0 < P^2 := sq_pos_of_ne_zero hp
  have big : 4*|Q| < P^2-4*Q := by rw [abs_of_neg neg]; omega
  have rep (X : A) : E.i (w+2*E.tr (c*X)) = E.i w + (2*c)*(X-E.bar X) := by
    rw [map_add,map_mul,map_ofNat,E.trace,map_mul E.bar,fc];ring
  intro X Y ix hx iy hy
  refine ⟨pair_pos E D ext (by omega) hx hy hw hc big (Or.inr (rep X)) (Or.inr (rep Y)),?_⟩
  push_cast at hw
  exact neg_product_fixed E.i E.inj E.bar inv fixed co hp (by omega) hq hn fail hc hw
    ((mul_comm _ _).trans ix) hx (rep X) ((mul_comm _ _).trans iy) hy (rep Y)

theorem high_compatible
    (inv : Function.Involutive E.bar) (fixed : ∀ x, E.bar x = x ↔ ∃ a, E.i a = x)
    (ext : ∀ j, ∃ τ : A →+* ℂ, ∀ x, τ (E.i x) = (D.σ j x : ℂ))
    (pos : 0 < v) (big : 2*v < P) (co : P.gcd v = 1) (hq : 4 ∣ v) (hn : 3 < n)
    (fail : ¬Witness P (v^2) n) (hw : (E.i w)^2 = ((P+2*v:ℤ):A))
    (hc : (2*c)^2 = (v:A)) (fc : E.bar c = c) : Compatible E D w c (2*n) := by
  have gap : 4*|v| < P+2*v := by rw [abs_of_pos pos]; omega
  have co' : P.gcd (v^2) = 1 := Int.isCoprime_iff_gcd_eq_one.mp
    (Int.isCoprime_iff_gcd_eq_one.mpr co).pow_right
  have disc : 4*v^2 < P^2 := by nlinarith
  have four : 4 ∣ v^2 := by rw [sq]; exact dvd_mul_of_dvd_left hq _
  have rep (X : A) : E.i (w+2*E.tr (c*X)) = E.i w + (2*c)*(X+E.bar X) := by
    rw [map_add,map_mul,map_ofNat,E.trace,map_mul E.bar,fc];ring
  intro X Y ix hx iy hy
  refine ⟨pair_pos E D ext (by omega) hx hy hw hc gap (Or.inl (rep X)) (Or.inl (rep Y)),?_⟩
  push_cast at hw
  exact high_product_fixed E.i E.inj E.bar inv fixed co' (by omega) disc four hn fail
    (by rw [Int.cast_pow]) hc hw ((mul_comm _ _).trans ix) (hx.pow (by omega) rfl) (rep X)
    ((mul_comm _ _).trans iy) (hy.pow (by omega) rfl) (rep Y)

#print axioms neg_compatible
#print axioms high_compatible
end LatticeTrace
