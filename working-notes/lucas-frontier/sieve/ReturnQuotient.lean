import FirstPrimes.RankFactors
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! Local test for a prime that already divides a term. The coefficient C
in this file equals -Q in the subtraction convention. -/
namespace FirstPrimes.ReturnQuotient
open FirstPrimes.Lucas
variable {P C : ℤ} {q m : ℕ}

/-- No division by an element vanishing modulo q is needed. -/
theorem residue (hp : q.Prime) (cp : IsCoprime P C) (hm : 0 < m)
    (hit : (q:ℤ) ∣ U P C m) (k : ℕ) :
    U (V P C m) (-(-C)^m) (2*k+1) ≡
      (↑(2*k+1 : ℕ) : ℤ) * (U P C (m+1)^k)^2 [ZMOD (q:ℤ)] := by
  letI : Fact q.Prime := ⟨hp⟩
  have hu : ((U P C m:ℤ):ZMod q) = 0 := (CharP.intCast_eq_zero_iff _ q _).mpr hit
  let x := ((U P C (m+1):ℤ):ZMod q)
  have hc : (C:ZMod q) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff _ q]
    exact RankFactors.coefficient cp hp hm hit
  have hv : ((V P C m:ℤ):ZMod q) = x+x := by
    rw [trace_eq, Int.cast_sub, Int.cast_mul, Int.cast_mul, hu, mul_zero,
      sub_zero, Int.cast_ofNat, two_mul]
  have he : x*x = (-(C:ZMod q))^m := by
    have w := congrArg (Int.castRingHom (ZMod q)) (cassini P C m)
    simp only [map_sub, map_pow, map_mul, map_neg, Int.coe_castRingHom,
      hu, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), sub_zero] at w
    exact (pow_two x).symm.trans w
  have non : x ≠ 0 := by
    intro hx
    rw [hx,zero_mul] at he
    exact pow_ne_zero _ (neg_ne_zero.mpr hc) he.symm
  have ht : ((-(-C)^m:ℤ):ZMod q) = -(x*x) := by rw [he]; push_cast; rfl
  rw [← ZMod.intCast_eq_intCast_iff]
  apply mul_left_cancel₀ non
  rw [CycloOrder.repeated _ _ x hv ht, Int.cast_mul, Int.cast_pow, Int.cast_pow,
    Int.cast_natCast, pow_succ, pow_mul, mul_comm 2 k]
  change (↑(k*2+1:ℕ) : ZMod q) * ((x^2)^k*x) =
    x * ((↑(k*2+1:ℕ) : ZMod q) * (x^k)^2)
  rw [← pow_mul, mul_comm 2 k, pow_mul]
  ring

theorem exclusion (hp : q.Prime) (cp : IsCoprime P C) (hm : 0 < m)
    (hit : (q:ℤ) ∣ U P C m) (k : ℕ)
    (nr : jacobiSym (↑(2*k+1:ℕ)) q = -1) {A : ℕ}
    (test : jacobiSym (U (V P C m) (-(-C)^m) (2*k+1)) A = 1)
    (y : ℕ) (pos : 0 < y) : A ≠ q*y^2 := by
  intro eq
  rw [eq,jacobiSym.mul_right' _ hp.pos.ne' (pow_ne_zero _ pos.ne'),
    jacobiSym.pow_right, jacobiSym.mod_left' (residue hp cp hm hit k),
    jacobiSym.mul_left,nr,jacobiSym.pow_left] at test
  nlinarith [sq_nonneg (jacobiSym (U P C (m+1)^k) q *
    jacobiSym (U (V P C m) (-(-C)^m) (2*k+1)) y)]

#print axioms residue
#print axioms exclusion
end FirstPrimes.ReturnQuotient
