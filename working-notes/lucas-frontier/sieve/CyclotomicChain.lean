import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.ZMod.Basic

/-! Evaluation of squarefree cyclotomic factors modulo eight. -/

namespace FirstPrimes.CyclotomicChain
open Polynomial Finset

theorem expand_eval {R : Type*} [CommRing R] {p n : ℕ}
    (hp : Nat.Prime p) (hdiv : ¬p ∣ n) (x : R) :
    eval x (cyclotomic (n*p) R) * eval x (cyclotomic n R) =
      eval (x^p) (cyclotomic n R) := by
  rw [← eval_mul, ← cyclotomic_expand_eq_cyclotomic_mul hp hdiv,
    expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X]

theorem eval_four {n : ℕ} (hn : 1 < n) (hs : Squarefree n) :
    eval (4 : ZMod 8) (cyclotomic n (ZMod 8)) = 5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    rw [mul_comm] at hk
    have hp2 := hp.two_le
    have h4 : (4 : ZMod 8)^p = 0 := by
      rw [show p = 2 + (p-2) by omega, pow_add, show (4 : ZMod 8)^2 = 0 by decide, zero_mul]
    by_cases hk1 : k = 1
    · rw [hk, hk1, one_mul]
      letI : Fact p.Prime := ⟨hp⟩
      apply (show ∀ x : ZMod 8, x * (4-1) = 0-1 → x = 5 by decide)
      rw [cyclotomic_prime, eval_finset_sum]
      simp only [eval_pow, eval_X]
      rw [geom_sum_mul, h4]
    have hsf : Squarefree (k*p) := hk ▸ hs
    have hsk := hsf.squarefree_of_dvd (dvd_mul_right k p)
    have hkn := hsk.ne_zero
    have hk2 : 1 < k := by omega
    have hdiv : ¬ p ∣ k := by
      intro h
      have hu := hsf p (mul_dvd_mul_right h p)
      rw [Nat.isUnit_iff] at hu
      omega
    have hlt : k < n := by
      rw [hk]
      simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt (show 0 < k by omega)
    apply (show ∀ x : ZMod 8, x * 5 = 1 → x = 5 by decide)
    rw [hk, ← ih k hlt hk2 hsk, expand_eval hp hdiv, h4,
      ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ hk2]


noncomputable def hom {R : Type*} [CommRing R] (n : ℕ) (x y : R) :=
  ∑ i ∈ range (n.totient+1), ((cyclotomic n ℤ).coeff i : R) * x^i * y^(n.totient-i)

theorem hom_eval {R : Type*} [CommRing R] (n : ℕ) (g y : R) :
    hom n (g*y) y = y^n.totient * eval g (cyclotomic n R) := by
  rw [← map_cyclotomic n (Int.castRingHom R), eval_map, eval₂_eq_sum_range,
    natDegree_cyclotomic, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n.totient := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_pow, Int.coe_castRingHom]
  calc
    _ = (y^i * y^(n.totient-i)) * (((cyclotomic n ℤ).coeff i : R) * g^i) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hi']

theorem hom_four {P : ZMod 8} (hP : P * 4 = 4) {n : ℕ} (hn : 2 < n)
    (hs : Squarefree n) : hom n (4 : ZMod 8) (P-4) = 5 := by
  have hy := (show ∀ z : ZMod 8, z * 4 = 4 → (z-4)^2 = 1 by decide) P hP
  have hxy := (show ∀ z : ZMod 8, z * 4 = 4 → 4*(z-4) = 4 by decide) P hP
  have h := hom_eval n 4 (P-4)
  rw [hxy, eval_four (by omega) hs] at h
  obtain ⟨a,ha⟩ := Nat.totient_even hn
  rw [h, ha, ← two_mul, pow_mul, hy, one_pow, one_mul]

end FirstPrimes.CyclotomicChain
