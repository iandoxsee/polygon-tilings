import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! The cyclic projection in sign-extension.md, Section 3.
The involution acts by inversion of the variable modulo X^N - 1.
Quotienting the group by the order-two subgroup identifies opposite
coefficients, i.e. reduces the polynomial modulo X^(N/2) - 1. -/

namespace CyclicSigns
open Polynomial
abbrev F := ZMod 2

private theorem step {A : F[X]} (ha : Squarefree A) (d j : ℕ)
    (hs : Squarefree (expand F d A)) (hd : A ∣ expand F d A)
    (hc : ∀ P : F[X], A ∣ expand F d P - P^(2^j))
    (k : ℕ) (P : F[X]) (h : A^(2*k) ∣ P * expand F d P) :
    A^k ∣ P := by
  obtain ⟨C₀,hC⟩ := hd
  rw [hC] at hs
  have cop : IsRelPrime A C₀ := fun e he hf => hs e (mul_dvd_mul he hf)
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    have base : A ∣ P * expand F d P := by
      have h1 := (pow_dvd_pow A (show 1 ≤ 2*(k+1) by omega)).trans h
      simpa only [pow_one] using h1
    have divP : A ∣ P := by
      apply ha.isRadical (2^j+1) P
      rw [pow_succ']
      have h1 := dvd_mul_of_dvd_right (hc P) P
      rw [mul_sub] at h1
      exact (dvd_sub_right base).mp h1
    obtain ⟨U,rfl⟩ := divP
    rw [map_mul, hC] at h
    have red : A^(2*k) ∣ C₀ * (U * expand F d U) := by
      have hn : A^2 ≠ 0 := pow_ne_zero _ ha.ne_zero
      apply (mul_dvd_mul_iff_left hn).mp
      rw [← pow_add, show 2 + 2*k = 2*(k+1) by omega]
      convert h using 1
      ring
    rw [pow_succ']
    exact mul_dvd_mul (dvd_refl _) (ih U (cop.pow_left.dvd_of_dvd_mul_left red))

private theorem subst_congr {e d t : ℕ} (hd : d ≡ t [MOD e]) (P : F[X]) :
    (X^e-1 : F[X]) ∣ expand F d P - expand F t P := by
  have modpow (a : ℕ) : (X^e-1 : F[X]) ∣ X^a-X^(a%e) := by
    have g := sub_dvd_pow_sub_pow (X^e : F[X]) 1 (a/e)
    rw [one_pow, ← pow_mul] at g
    have v := dvd_mul_of_dvd_left g (X^(a%e))
    rw [sub_mul, ← pow_add, Nat.div_add_mod, one_mul] at v
    exact v
  have g : (X^e-1 : F[X]) ∣ X^d-X^t := by
    have w := modpow d
    rw [show d%e = t%e from hd] at w
    simpa only [sub_sub_sub_cancel_right] using dvd_sub w (modpow t)
  induction P using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hp hr
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, expand_C, expand_C, map_pow,
        map_pow, expand_X, expand_X, ← mul_sub]
    exact dvd_mul_of_dvd_right (g.trans (sub_dvd_pow_sub_pow _ _ _)) _

private theorem sep {n : ℕ} (hn : Odd n) : Squarefree (X^n - 1 : F[X]) := by
  refine ((X_pow_sub_one_separable_iff (F := F) (n := n)).mpr ?_).squarefree
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => Nat.not_even_iff_odd.mpr hn (even_iff_two_dvd.mpr h)

/-- N = e * 2^(b+1), with e odd. The polynomial P records signs in cyclic
order. The hypothesis says that every cyclic autocorrelation is even.
The conclusion says that the sums of the opposite coefficients vanish. -/
theorem cyclic_projection (P : F[X]) (e b j : ℕ) (he : Odd e)
    (hf : e ∣ 2^j + 1)
    (hp : (X^(e*2^(b+1))-1 : F[X]) ∣ P * expand F (e*2^(b+1)-1) P) :
    (X^(e*2^b)-1 : F[X]) ∣ P := by
  let d := e*2^(b+1)-1
  have hepos : 0 < e := by obtain ⟨t,ht⟩ := he; omega
  have hpos : 0 < e*2^b := Nat.mul_pos hepos (by positivity)
  have hD : d+1 = e*2^(b+1) := by
    unfold d
    rw [pow_succ, ← Nat.mul_assoc]; omega
  have hodd : Odd d := by
    use e*2^b - 1
    rw [pow_succ, ← Nat.mul_assoc] at hD
    omega
  have hd : d ≡ 2^j [MOD e] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
    exact (Nat.modEq_zero_iff_dvd.mpr (hD.symm ▸ dvd_mul_right e (2^(b+1)) :
      e ∣ d+1)).trans (Nat.modEq_zero_iff_dvd.mpr hf).symm
  have hs : Squarefree (expand F d (X^e-1)) := by
    rw [map_sub, map_pow, expand_X, map_one, ← pow_mul]
    exact sep (Nat.odd_mul.mpr ⟨hodd,he⟩)
  have hdiv : (X^e-1 : F[X]) ∣ expand F d (X^e-1) := by
    rw [map_sub, map_pow, expand_X, map_one, ← pow_mul, Nat.mul_comm, pow_mul]
    simpa only [one_pow] using sub_dvd_pow_sub_pow (X^e : F[X]) 1 d
  have hc (Y : F[X]) : (X^e-1 : F[X]) ∣ expand F d Y - Y^(2^j) := by
    have h := map_expand_pow_char 2 Y j
    rw [RingHom.ext_zmod (frobenius F 2 ^ j) (RingHom.id F), map_id] at h
    rw [← h]
    exact subst_congr hd Y
  have hpow (n : ℕ) : (X^e-1 : F[X])^(2^n) = X^(e*2^n)-1 := by
    rw [sub_pow_expChar_pow _ _ _ (p := 2), one_pow, pow_mul]
  rw [← hpow]
  apply step (sep he) d j hs hdiv hc
  rw [Nat.mul_comm 2, ← pow_succ, hpow]
  exact hp

#print axioms cyclic_projection
end CyclicSigns
