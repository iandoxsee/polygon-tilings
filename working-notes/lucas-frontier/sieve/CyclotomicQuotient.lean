import CyclotomicChain
import Mathlib.Algebra.Polynomial.Reverse

/-! The quotient test, including the reciprocal polynomial identity. -/
namespace FirstPrimes.CyclotomicChain
open Polynomial Finset

variable {K : Type*} [CommRing K] [IsDomain K]

private theorem rev_sub (n : ℕ) :
    (X^n - 1 : K[X]).reverse = -(X^n - 1) := by
  have h1 : ((1 : K[X]).reverse) = 1 := by simpa using reverse_C (1 : K)
  have h2 : (X^n : K[X]).reverse = 1 := by simpa [h1] using reverse_mul_X_pow (1 : K[X]) n
  have h := reverse_add_C (X^n : K[X]) (-1 : K)
  rw [h2, natDegree_X_pow, map_neg, map_one] at h
  rw [sub_eq_add_neg, h]
  ring

private theorem rev_geom (n : ℕ) :
    (∑ i ∈ range n, (X : K[X])^i).reverse = ∑ i ∈ range n, (X : K[X])^i := by
  have h := congrArg reverse (geom_sum_mul (X : K[X]) n)
  have hr : (X - 1 : K[X]).reverse = -(X - 1) := by simpa using rev_sub (K:=K) 1
  rw [reverse_mul_of_domain, hr, rev_sub, mul_neg, neg_inj, ← geom_sum_mul] at h
  exact mul_right_cancel₀ (show (X - 1 : K[X]) ≠ 0 by simpa using X_sub_C_ne_zero (1 : K)) h

private theorem rev_prod (s : Finset ℕ) :
    (∏ i ∈ s, cyclotomic i K).reverse = ∏ i ∈ s, (cyclotomic i K).reverse := by
  induction s using Finset.induction_on with
  | empty => simpa using reverse_C (1 : K)
  | @insert a s ha ih => rw [prod_insert ha, prod_insert ha, reverse_mul_of_domain, ih]

theorem rev_cyclo {n : ℕ} (hn : 1 < n) :
    (cyclotomic n K).reverse = cyclotomic n K := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hpos : 0 < n := by omega
    let s := n.divisors.erase 1
    have hns : n ∈ s := mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩⟩
    have h := rev_geom (K:=K) n
    rw [← prod_cyclotomic_eq_geom_sum hpos, ← mul_prod_erase s _ hns,
      reverse_mul_of_domain, rev_prod] at h
    have he : ∏ i ∈ s.erase n, (cyclotomic i K).reverse =
        ∏ i ∈ s.erase n, cyclotomic i K := by
      refine prod_congr rfl fun i hi => ?_
      obtain ⟨hin, hi⟩ := mem_erase.mp hi
      obtain ⟨hi1, hi⟩ := mem_erase.mp hi
      have hd := (Nat.mem_divisors.mp hi).1
      have hp := Nat.pos_of_dvd_of_pos hd hpos
      exact ih i (lt_of_le_of_ne (Nat.le_of_dvd hpos hd) hin) (by omega)
    rw [he] at h
    exact mul_right_cancel₀ (prod_ne_zero_iff.mpr fun i _ => cyclotomic_ne_zero i K) h


section FieldTest
variable {F : Type*} [Field F]

theorem reciprocal {H : ℕ} (hH : 1 < H) {g : F} (hg : g ≠ 0) :
    eval g⁻¹ (cyclotomic H F) * g^H.totient = eval g (cyclotomic H F) := by
  letI : Invertible g := invertibleOfNonzero hg
  have h := eval₂_reverse_mul_pow (RingHom.id F) g (cyclotomic H F)
  rw [invOf_eq_inv, rev_cyclo hH, natDegree_cyclotomic] at h
  exact h

theorem quotient {H q : ℕ} (hH : 2 < H) (hq : q.Prime) (hd : ¬ q ∣ H)
    {g : F} (hg : g ≠ 0) (hn : eval g (cyclotomic H F) ≠ 0)
    (hp : g^(q-1) = 1 ∨ g^(q+1) = 1) (y : F) :
    hom (H*q) (g*y) y = (g*y*y)^((H*q).totient / 2) := by
  obtain ⟨a,ha⟩ := Nat.totient_even hH
  rw [← two_mul] at ha
  have he := expand_eval hq hd g
  have hφ : (H*q).totient = 2 * (a * (q-1)) := by
    rw [Nat.totient_mul (hq.coprime_iff_not_dvd.mpr hd).symm, Nat.totient_prime hq, ha,
      mul_assoc]
  rw [hom_eval, hφ, Nat.mul_div_cancel_left _ (by decide), show g*y*y = y^2*g by ring,
    mul_pow, ← pow_mul]
  apply congrArg (_ * ·)
  apply mul_right_cancel₀ hn
  rw [he]
  have hq2 := hq.two_le
  rcases hp with hp|hp
  · have h : g^q = g := by
      rw [← Nat.sub_add_cancel (show 1 ≤ q by omega), pow_succ, hp, one_mul]
    rw [h, mul_comm a, pow_mul, hp, one_pow, one_mul]
  · have h : g^q = g⁻¹ := by
      apply mul_right_cancel₀ hg
      rw [← pow_succ, hp, inv_mul_cancel₀ hg]
    have hi : g^(a*(q-1)) * g^H.totient = 1 := by
      rw [← pow_add, ha, mul_comm 2, ← Nat.mul_add, show q-1+2 = q+1 by omega,
        mul_comm a, pow_mul, hp, one_pow]
    rw [h, ← reciprocal (by omega : 1 < H) hg, mul_left_comm, hi, mul_one]


end FieldTest
end FirstPrimes.CyclotomicChain
