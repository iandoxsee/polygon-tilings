import HighFactor
import SplitBranch

/-! Descend the equal-or-coprime dichotomy twice to compare two fourth-root
factors. The second radical can change sign across real embeddings.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SplitProduct
open FirstPrimes.SplitLucas

variable {R F : Type} [CommRing R] [CommRing F] [IsDomain R] [CharZero R] [IsDomain F]
    {Y Y' X X' v w u : R} {A A' : F} {P Q : ℤ} {n : ℕ}

theorem high_product_fixed (i : F →+* R) (inj : Function.Injective i)
    (bar : R →+* R) (inv : Function.Involutive bar)
    (fixed : ∀ x : R, bar x = x ↔ ∃ a : F, i a = x)
    (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) (fail : ¬Witness P Q n)
    (hv : v^2 = (Q:R)) (hu : u^2 = v) (hw : w^2 = (P:R)+2*v)
    (hy : Y*Y' = 1) (hz : IsPrimitiveRoot ((Y^2)^2) n) (ha : i A = w+u*(Y+Y'))
    (hy' : X*X' = 1) (hz' : IsPrimitiveRoot ((X^2)^2) n) (ha' : i A' = w+u*(X+X')) :
    ∃ d y : F, A*A'*d=y^2 ∧ IsCoprime (A*A') d := by
  have h : 0 < n := by omega
  have sy : Y^2*Y'^2 = 1 := by rw [← mul_pow,hy,one_pow]
  have sx : X^2*X'^2 = 1 := by rw [← mul_pow,hy',one_pow]
  obtain ⟨nz,dvd,sep⟩ := blocks co hp hd hq hn fail hz hz'
  have hnv : (-v)^2 = (Q:R) := by rw [neg_sq,hv]
  have un := failure_unitary co hp hd hq hn fail hnv sy hz
  have first := children sep (split_identity h hnv sy hz)
    (split_identity h hnv sx hz') nz dvd un
  have split := children first (high_split_identity hu hw hy)
    (high_split_identity hu hw hy') nz (Exists.imp (fun _ e => e.1) un)
    (high_failure_unitary co hp hd hq hn fail hv hu hw hy hz)
  rw [← ha,← ha'] at split
  exact product_fixed i inj bar inv fixed split
    (high_failure_fixed_nat i inj bar inv fixed co hp hd hq hn fail hv hu hw hy hz ha)
    (high_failure_fixed_nat i inj bar inv fixed co hp hd hq hn fail hv hu hw hy' hz' ha')

#print axioms high_product_fixed
end FirstPrimes.SplitProduct
