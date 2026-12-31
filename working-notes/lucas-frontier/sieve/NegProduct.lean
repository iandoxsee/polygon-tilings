import NegFactor
import SplitBranch

/-! Taking products makes the signs uniform. At equal inputs the product
is a square. Else the coprime branches remain a unitary divisor.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SplitProduct
open FirstPrimes.SplitLucas

variable {R F : Type} [CommRing R] [CommRing F] [IsDomain R] [CharZero R] [IsDomain F]
    {Z W Z' W' v w : R} {A A' : F} {P Q : ℤ} {n : ℕ}

theorem neg_product_fixed (i : F →+* R) (inj : Function.Injective i)
    (bar : R →+* R) (inv : Function.Involutive bar)
    (fixed : ∀ x : R, bar x = x ↔ ∃ a : F, i a = x)
    (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) (fail : ¬Witness P Q n)
    (hv : v^2 = (Q:R)) (hdw : w^2 = (P:R)^2 - 4*(Q:R))
    (hw : Z*W = 1) (hz : IsPrimitiveRoot (Z^2) n) (ha : i A = w+v*(Z-W))
    (hw' : Z'*W' = 1) (hz' : IsPrimitiveRoot (Z'^2) n) (ha' : i A' = w+v*(Z'-W')) :
    ∃ d y : F, A*A'*d=y^2 ∧ IsCoprime (A*A') d := by
  have h : 0 < n := by omega
  obtain ⟨nz,dvd,sep⟩ := blocks co hp hd hq hn fail hz hz'
  have split := children sep (neg_split_identity h hv hdw hw hz)
    (neg_split_identity h hv hdw hw' hz') nz dvd (neg_failure_unitary co hp hd hq hn fail hv hdw hw hz)
  rw [← ha,← ha'] at split
  exact product_fixed i inj bar inv fixed split
    (neg_failure_fixed_nat i inj bar inv fixed co hp hd hq hn fail hv hdw hw hz ha)
    (neg_failure_fixed_nat i inj bar inv fixed co hp hd hq hn fail hv hdw hw' hz' ha')

#print axioms neg_product_fixed
end FirstPrimes.SplitProduct
