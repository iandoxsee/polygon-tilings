import FirstPrimes.Cyclic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! The degree-ten quotient is a domain. Check signs at every real place. -/
namespace FirstPrimes.RealPlace
open FirstPrimes.Index25 (O θ F fZ)
open Polynomial
noncomputable section

private def tail : ℤ[X] := -4*X^9 + 34*X^8 - 160*X^7 + 455*X^6 -
  801*X^5 + 860*X^4 - 535*X^3 + 175*X^2 - 25*X + 1

private def shifted : ℤ[X] := X^10 + C 5 * tail

private theorem change_var : algEquivAevalXAddC (-2:ℤ) fZ = shifted := by
  have hx : algEquivAevalXAddC (-2:ℤ) X = X-2 := by
    simp [algEquivAevalXAddC_apply, sub_eq_add_neg]
  unfold fZ shifted tail
  simp only [F, map_sub, map_add, map_pow, map_mul, map_one, map_ofNat, hx]
  ring

theorem irreducible : Irreducible fZ := by
  rw [← MulEquiv.irreducible_iff (algEquivAevalXAddC (-2:ℤ)), change_var]
  have hm : shifted.Monic := by
    apply monic_X_pow_add
    unfold tail
    compute_degree!
  have hd : shifted.degree = 10 := by
    apply degree_eq_of_le_of_coeff_ne_zero
    · unfold shifted tail
      compute_degree!
    · unfold shifted tail
      refine ne_of_eq_of_ne ?_ (show (1:ℤ) ≠ 0 by decide)
      compute_degree!
  have hp : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  apply irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    decide
  · intro n h
    rw [hd] at h
    have hn : n < 10 := by exact_mod_cast h
    rw [shifted, coeff_add, coeff_X_pow, if_neg hn.ne, zero_add, coeff_C_mul,
      Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  · rw [hd]; decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_zero_eq_eval_zero]
    have hc : eval 0 shifted = 5 := by simp [shifted, tail]
    rw [hc]
    decide
  · exact hm.isPrimitive

instance domain : IsDomain O := AdjoinRoot.isDomain_of_prime irreducible.prime

theorem inside (x : ℝ) (h : F x = 0) : -2 < x ∧ x < 2 := by
  let a := (x^2-4)*(x^2-1)+1
  let g := x*a
  have hg : g^2-g-1 = 0 := by
    unfold g a
    unfold F at h
    linear_combination h
  have hb : g^2 < 4 := by nlinarith [sq_nonneg (g-2)]
  have hs : x^2 < 4 := by
    by_contra! hh
    have ha : 1 ≤ a := by
      unfold a
      exact le_add_of_nonneg_left (mul_nonneg (by linarith) (by linarith))
    have ha2 : 1 ≤ a^2 := by nlinarith
    have he : 4*1 ≤ x^2*a^2 := mul_le_mul hh ha2 (by norm_num) (sq_nonneg _)
    rw [show g = x*a from rfl, mul_pow] at hb
    linarith
  constructor <;> nlinarith [sq_nonneg (x+2), sq_nonneg (x-2)]

def Positive (b : O) : Prop := ∀ σ : O →+* ℝ, 0 < σ b

theorem sides (σ : O →+* ℝ) : 0 < 2 + σ θ ∧ 0 < 2 - σ θ := by
  have h := Cyclic.theta_root
  have he : F (σ θ) = 0 := by
    simpa only [F, map_add, map_sub, map_pow, map_mul, map_ofNat, map_one, map_zero]
      using congrArg σ h
  obtain ⟨hl,hr⟩ := inside _ he
  constructor <;> linarith

theorem positive_lambda : Positive (2+θ) := by
  intro σ
  rw [map_add, map_ofNat]
  exact (sides σ).1

theorem positive_elements (p c : ℤ) (hp : 0 < p) (hd : 0 < p^2+4*c) :
    Positive ((p:O)^2 + c*(2-θ)) ∧ Positive ((p:O)^2 + c*(2+θ)) := by
  have hp' : 0 < (p:ℝ)^2 := by exact_mod_cast (pow_pos hp 2)
  have hd' : 0 < (p:ℝ)^2+4*c := by exact_mod_cast hd
  constructor <;> intro σ <;>
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_intCast]
  · have hf := add_pos (mul_pos (sides σ).1 hp') (mul_pos (sides σ).2 hd')
    linarith only [hf]
  · have hf := add_pos (mul_pos (sides σ).2 hp') (mul_pos (sides σ).1 hd')
    linarith only [hf]

end
end FirstPrimes.RealPlace
