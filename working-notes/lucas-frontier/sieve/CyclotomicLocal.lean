import Mathlib.Tactic.LinearCombination
import CyclotomicResidue
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

namespace FirstPrimes.CyclotomicChain
open Polynomial FirstPrimes.Lucas
variable {P Q : ℤ} {H q j k l : ℕ} [Fact l.Prime]

theorem at_Q {n : ℕ} (hn : 2 < n) (hc : IsCoprime P (-Q)) (hlQ : (l:ℤ) ∣ Q) :
    (value n P Q : ZMod l) ≠ 0 ∧ IsSquare (value n P Q : ZMod l) := by
  have hQ := (ZMod.intCast_zmod_eq_zero_iff_dvd Q l).mpr hlQ
  have hP := (hc.map (Int.castRingHom (ZMod l))).ne_zero_or_ne_zero
  simp [hQ] at hP
  have he := specialize hn (show (P:ZMod l) = 0*(P:ZMod l) + P by simp)
    (show (Q:ZMod l) = 0*(P:ZMod l)*P by simp [hQ])
  rw [hom_eval, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ (by omega), mul_one] at he
  rw [he]
  exact ⟨pow_ne_zero _ hP, (Nat.totient_even hn).isSquare_pow _⟩

private theorem roots {F : Type} [Field F] [IsAlgClosed F] (p t : F) (ht : t ≠ 0) :
    ∃ g b : F, g ≠ 0 ∧ b ≠ 0 ∧ p = g*b+b ∧ t = g*b*b := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root
    (C (1:F)*X^2 + C (-p)*X + C t) (by rw [degree_quadratic one_ne_zero]; decide)
  simp only [IsRoot.def, eval_mul, eval_add, eval_pow, eval_X, eval_C, one_mul] at hb
  have he : t = (p-b)*b := by
    rw [← sub_eq_zero]
    linear_combination hb
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (he ▸ ht : (p-b)*b ≠ 0)
  have hp0 : p-b ≠ 0 := left_ne_zero_of_mul (he ▸ ht : (p-b)*b ≠ 0)
  refine ⟨(p-b)/b,b,div_ne_zero hp0 hb0,hb0,?_,?_⟩
  · rw [div_mul_cancel₀ _ hb0, sub_add_cancel]
  · rw [div_mul_cancel₀ _ hb0, ← he]

theorem local_test (hc : IsCoprime P (-Q)) (hl : l ≠ 2) (hlH : ¬ l ∣ H)
    (hH : 2 < H) (hq : q.Prime) (ho : q ≠ 2) (hd : ¬ q ∣ H) (hj : H ∣ j)
    (hpair : (q-1=2*j ∧ q+1=2*k) ∨ (q+1=2*j ∧ q-1=2*k))
    (hit : (l:ℤ) ∣ Q ∨ (l:ℤ) ∣ P ∨ (l:ℤ) ∣ V P (-Q) j ∨
      (l:ℤ) ∣ V P (-Q) k ∨ (l:ℤ) ∣ U P (-Q) k) :
    (value (H*q) P Q : ZMod l) ≠ 0 ∧ IsSquare (value (H*q) P Q : ZMod l) := by
  by_cases hlQ : (l:ℤ) ∣ Q
  · exact at_Q (lt_of_lt_of_le hH (Nat.le_mul_of_pos_right _ hq.pos)) hc hlQ
  let F := AlgebraicClosure (ZMod l)
  have hu : (Q:F) ≠ 0 := by
    let f := ZMod.castHom (dvd_refl l) F
    intro h
    apply hlQ
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd Q l).mp
    apply f.injective
    rwa [map_intCast, map_zero]
  obtain ⟨g,b,hg,hb,hP,hQ⟩ := roots (P:F) Q hu
  exact neighbor_residue hl hlH hH hq ho hd hj hpair hg hb hP hQ (hit.resolve_left hlQ)

end FirstPrimes.CyclotomicChain

namespace FirstPrimes.CyclotomicChain
open FirstPrimes.Lucas
variable {P Q : ℤ} {H q j k l : ℕ}

theorem rank_divides_U [Fact q.Prime] {F : Type} [Field F] [CharP F q]
    {g b : F} (hb : b ≠ 0) (hP : (P:F) = g*b+b) (hQ : (Q:F) = g*b*b)
    (hord : IsPrimitiveRoot g H) (hH : 2 < H) (hj : H ∣ j) :
    (q:ℤ) ∣ U P (-Q) j := by
  have hg : g ≠ 1 := by
    intro h
    have hd := hord.dvd_of_pow_eq_one 1 (by rw [h, one_pow])
    exact (by omega : ¬ H ≤ 1) (Nat.le_of_dvd (by decide) hd)
  have he := U_cast hP hQ j
  have ht : g^j = 1 := by
    obtain ⟨a,rfl⟩ := hj
    rw [pow_mul, hord.pow_eq_one, one_pow]
  rw [mul_pow, ht, one_mul, sub_self, ← sub_one_mul] at he
  have hz := (mul_eq_zero.mp he).resolve_right (mul_ne_zero (sub_ne_zero.mpr hg) hb)
  let f := ZMod.castHom (dvd_refl q) F
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  apply f.injective
  rwa [map_intCast, map_zero]

/-- The exceptional primes of H require the signed square class and
coprimality. Neither of these hypotheses is used away from H. -/
theorem all_odd_tests [Fact l.Prime] (hc : IsCoprime P (-Q)) (hl : l ≠ 2)
    (hH : 2 < H) (hq : q.Prime) (ho : q ≠ 2) (hd : ¬ q ∣ H) (hj : H ∣ j)
    (hpair : (q-1=2*j ∧ q+1=2*k) ∨ (q+1=2*j ∧ q-1=2*k))
    (hit : (l:ℤ) ∣ Q ∨ (l:ℤ) ∣ P ∨ (l:ℤ) ∣ V P (-Q) j ∨
      (l:ℤ) ∣ V P (-Q) k ∨ (l:ℤ) ∣ U P (-Q) k)
    (hcop : IsCoprime (value (H*q) P Q) (H:ℤ))
    {y : ℤ} (hs : value (H*q) P Q = (q:ℤ)*y^2 ∧ q-1=2*j ∨
      value (H*q) P Q = -(q:ℤ)*y^2 ∧ q+1=2*j) :
    (value (H*q) P Q : ZMod l) ≠ 0 ∧ IsSquare (value (H*q) P Q : ZMod l) := by
  by_cases hlH : l ∣ H
  · have hz := (ZMod.natCast_eq_zero_iff H l).mpr hlH
    have hu := (hcop.map (Int.castRingHom (ZMod l))).ne_zero_or_ne_zero
    simp [hz] at hu
    refine ⟨hu, ⟨(y : ZMod l), ?_⟩⟩
    have hj0 := (ZMod.natCast_eq_zero_iff j l).mpr (hlH.trans hj)
    have hq2 := hq.two_le
    rcases hs with ⟨ha,h⟩|⟨ha,h⟩
    · rw [ha, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        show q = 2*j+1 by omega, Nat.cast_add, Nat.cast_mul, hj0]
      ring
    · have he : (q:ZMod l)+1 = 0 := by
        rw [← Nat.cast_add_one, h, Nat.cast_mul, hj0, mul_zero]
      rw [ha, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_natCast,
        eq_neg_of_add_eq_zero_left he]
      ring
  exact local_test hc hl hlH hH hq ho hd hj hpair hit

end FirstPrimes.CyclotomicChain
