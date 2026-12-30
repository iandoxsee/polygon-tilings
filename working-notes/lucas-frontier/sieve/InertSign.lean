import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Ring

/-! Recovering a signed norm at an inert index prime.

Here p is the inert prime, v its exponent in the index, and d = φ(p^v).
The trace-polynomial reduction and norm identities are inputs. Frobenius
on the residue field is represented by the p-th power map. The proof only
needs a field of characteristic p containing all the residues.
Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.InertSign

variable {p v : ℕ} [Fact p.Prime] {F : Type*} [Field F] [CharP F p]

private theorem int_power (a : ℤ) (t : ℕ) : (a : F) ^ (p^t) = a := by
  have f : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  simpa only [map_pow,map_intCast] using
    congrArg f (ZMod.pow_card_pow (n := t) (a : ZMod p))

private theorem euler (a : ℤ) : (legendreSym p a : F) = (a : F) ^ (p/2) := by
  have f : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  simpa only [map_pow,map_intCast] using congrArg f (legendreSym.eq_pow p a)

/-- Inertness makes Frobenius the quadratic conjugation. The two
coordinates may be arbitrary elements of the prime field. -/
theorem inert_conjugation (hp : p ≠ 2) (B : ℤ) (r : F)
    (hr : r^2 = B) (hinert : legendreSym p B = -1)
    (ι : ZMod p →+* F) (x y : ZMod p) :
    (ι x + ι y * r)^p = ι x - ι y * r := by
  have pp : p.Prime := Fact.out
  have hh : 2 * (p/2) + 1 = p := by
    obtain ⟨k,hk⟩ := pp.odd_of_ne_two hp
    omega
  have hrp : r^p = -r := by
    calc r ^ p = r ^ (2 * (p/2) + 1) := by rw [hh]
         _ = -r := by rw [pow_succ, pow_mul, hr, ← euler (p := p), hinert]; simp
  rw [add_pow_char, mul_pow, hrp, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]
  ring

theorem inert_norm (hp : p ≠ 2) (B : ℤ) (r : F)
    (hr : r^2 = B) (hinert : legendreSym p B = -1)
    (ι : ZMod p →+* F) (x y : ZMod p) :
    (ι x + ι y * r)^(p+1) = (ι x)^2 - (B : F) * (ι y)^2 := by
  rw [pow_succ, inert_conjugation hp B r hr hinert ι x y, ← hr]
  ring

/-- Multiplying by Q^(jd/2) before reducing leaves one Euler power.
All repeated powers of p disappear by Frobenius on the prime field. -/
theorem frobenius (hp : p ≠ 2) (hv : 0 < v) (j : ℕ) (C : ℤ)
    (A X z Q : F)
    (red : X * z ^ 2 = A ^ Nat.totient (p ^ v))
    (norm : A ^ (p+1) * Q ^ j = C) :
    (legendreSym p C : F) =
      X ^ (p/2) * (X * z ^ (p+1) * Q ^ (j * (Nat.totient (p^v)/2))) := by
  have pp : p.Prime := Fact.out
  have hh : 2 * (p/2) = p-1 := by
    obtain ⟨k,hk⟩ := pp.odd_of_ne_two hp
    omega
  let m := p^(v-1) * (p/2)
  have hd : Nat.totient (p^v) = 2*m := by
    rw [Nat.totient_prime_pow pp hv, ← hh]
    unfold m
    ring
  have hk : p + 1 = 2 * (p/2 + 1) := by have := pp.two_le; omega
  have ex : (p+1)*m = Nat.totient (p^v) * (p/2 + 1) := by
    rw [hd, hk]; ring
  have hc : (legendreSym p C : F) = (C : F) ^ m := by
    rw [euler, show m = p^(v-1) * (p/2) from rfl, pow_mul, int_power (p := p)]
  calc
    _ = (A ^ (p+1) * Q ^ j) ^ m := by rw [norm,hc]
    _ = (X * z^2) ^ (p/2+1) * Q ^ (j*m) := by
      rw [mul_pow, ← pow_mul, ex, pow_mul A, ← red, pow_mul Q]
    _ = _ := by
      rw [mul_pow, ← pow_mul z, ← hk, pow_succ X, hd, Nat.mul_div_cancel_left _ (by decide : 0<2)]
      ring

/-- Section 2. No scaling or rational square-class factor is required. -/
theorem signed_norm (hp : p ≠ 2) (hv : 0 < v) (C : ℤ) (A R : F)
    (red : R ^ 2 = A ^ Nat.totient (p ^ v)) (norm : A ^ (p+1) = C) :
    R ^ (p+1) = (legendreSym p C : F) := by
  simpa using (frobenius hp hv 0 C A 1 R 1 (by simpa using red)
    (by simpa using norm)).symm

omit [Fact p.Prime] in
private theorem lift_sign (hp : p ≠ 2) {a b : ℤ} (ha : a^2 = 1) (hb : b^2 = 1)
    (eq : (a : F) = (b : F)) : a = b := by
  have ne : (-1 : F) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two (by
    rw [ringChar.eq F p]; exact hp)
  rcases sq_eq_one_iff.mp ha with rfl|rfl <;>
    rcases sq_eq_one_iff.mp hb with rfl|rfl
  · rfl
  · exact (ne (by simpa only [Int.cast_neg, Int.cast_one] using eq.symm)).elim
  · exact (ne (by simpa only [Int.cast_neg, Int.cast_one] using eq)).elim
  · rfl

/-- Section 5. With t = -σ and C the complementary cyclotomic value,
the norm input is N(A_h) Q^j = C t^j. The signed input is the reduction
of X N(z) Q^(j_s/2) = ε y, where c = ε times the common sign of y at
the index primes. The conclusion is an equality of integer signs. -/
theorem common_test (hp : p ≠ 2) (hv : 0 < v) (j : ℕ) (C t X c : ℤ)
    (A z Q : F) (ht : t^2 = 1) (hc : c^2 = 1)
    (hC : (C : ZMod p) ≠ 0) (hX : (X : ZMod p) ≠ 0)
    (red : (X : F) * z ^ 2 = A ^ Nat.totient (p^v))
    (norm : A ^ (p+1) * Q ^ j = (C : F) * (t : F)^j)
    (signed : (X : F) * z ^ (p+1) * Q ^ (j * (Nat.totient (p^v)/2)) = c) :
    legendreSym p C * legendreSym p t ^ j = c * legendreSym p X := by
  have ht' : (t : ZMod p) ≠ 0 := by
    rcases sq_eq_one_iff.mp ht with rfl|rfl <;> simp
  apply lift_sign (F := F) hp
  · rw [mul_pow,legendreSym.sq_one p hC, ← pow_mul, Nat.mul_comm j 2, pow_mul,
      legendreSym.sq_one p ht',one_pow,one_mul]
  · rw [mul_pow,hc,legendreSym.sq_one p hX,one_mul]
  have eq := frobenius hp hv j (C*t^j) A (X:F) z Q red
    (by rw [Int.cast_mul,Int.cast_pow,norm])
  have hpow : legendreSym p (t^j) = legendreSym p t ^ j :=
    map_pow (legendreSym.hom p) t j
  rw [legendreSym.mul,hpow,signed, ← euler (p := p),mul_comm _ (c:F)] at eq
  rw [Int.cast_mul c]
  exact eq

/-- The particular specialization in Section 2, with no square-class
coefficient. The sign of the rational norm is preserved in ℤ. -/
theorem unscaled_test (hp : p ≠ 2) (hv : 0 < v) (C c : ℤ) (A R : F)
    (hc : c^2 = 1) (hC : (C : ZMod p) ≠ 0)
    (red : R ^ 2 = A ^ Nat.totient (p ^ v)) (norm : A ^ (p+1) = C)
    (signed : R ^ (p+1) = (c : F)) :
    legendreSym p C = c :=
  lift_sign hp (legendreSym.sq_one p hC) hc ((signed_norm hp hv C A R red norm).symm.trans signed)

#print axioms inert_conjugation
#print axioms inert_norm
#print axioms frobenius
#print axioms signed_norm
#print axioms common_test
#print axioms unscaled_test

end FirstPrimes.InertSign
