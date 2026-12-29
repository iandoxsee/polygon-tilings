import CyclotomicValue
import FirstPrimes.CycloOrder

/-!
# The integral Lucas divisor product for every pair of integer coefficients

Write the two roots as g*y and y. The geometric sum in g, multiplied by
y^(n-1), is the Lucas term even at a repeated root. Factoring the sum and
splitting the power of y by the totient identity gives the divisor product.
For Q=0 take g=0 and y=P, so no nonvanishing assumption is needed.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with
the mathematics, formalization and checks.
-/

namespace FirstPrimes.CyclotomicChain
open Polynomial Finset FirstPrimes.Lucas FirstPrimes.CycloOrder

/-- The paired-coefficient formula applies above two.
Index two has degree one and contributes P. The product omits index one. -/
noncomputable def factor (P Q : ℤ) (n : ℕ) : ℤ :=
  if n = 2 then P else value n P Q

variable {K : Type} [Field K] {P Q : ℤ} {g y : K} {n : ℕ}

theorem scaled_factor (hn : 1<n) (hp : (P:K) = g*y+y) (hq : (Q:K) = g*y*y) :
    (factor P Q n : K) = y^n.totient * eval g (cyclotomic n K) := by
  unfold factor
  split
  next h =>
    subst n
    rw [hp, Nat.totient_two, cyclotomic_two, eval_add, eval_X, eval_one]
    ring
  next h => rw [specialize (by omega : 2<n) hp hq, hom_eval]

private theorem first_order (hp : (P:K) = g*y+y) (hq : (Q:K) = g*y*y) (k : ℕ) :
    ((U P (-Q) (k+1) : ℤ) : K) = (g*y)*((U P (-Q) k : ℤ) : K) + y^k := by
  induction k with
  | zero => simp [U]
  | succ k ih =>
    rw [U.eq_3, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_neg, hp, hq,
      ih, pow_succ]
    ring

theorem scaled_term (hp : (P:K) = g*y+y) (hq : (Q:K) = g*y*y) (k : ℕ) :
    ((U P (-Q) (k+1) : ℤ) : K) = y^k * ∑ i ∈ range (k+1), g^i := by
  induction k with
  | zero => simp [U]
  | succ k ih =>
    rw [first_order hp hq, ih, geom_sum_succ (n := k+1), pow_succ]
    ring

theorem scaled_product (hn : 0<n) (hp : (P:K) = g*y+y) (hq : (Q:K) = g*y*y) :
    ((U P (-Q) n : ℤ) : K) = ∏ d ∈ n.divisors.erase 1, (factor P Q d : K) := by
  have hv : (∑ d ∈ n.divisors.erase 1, d.totient) = n-1 := by
    have h := add_sum_erase n.divisors Nat.totient
      (Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩)
    rw [Nat.totient_one,Nat.sum_totient] at h
    omega
  have hterm := scaled_term hp hq (n-1)
  rw [Nat.sub_add_cancel hn] at hterm
  have hd (d : ℕ) (hh : d ∈ n.divisors.erase 1) : 1 < d := by
    obtain ⟨h1,hd⟩ := mem_erase.mp hh
    have := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn
    omega
  rw [hterm, Finset.prod_congr rfl (fun d h => scaled_factor (hd d h) hp hq),
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hv, ←eval_prod,
    prod_cyclotomic_eq_geom_sum hn, eval_finset_sum]
  simp only [eval_pow,eval_X]

/-- Product in the FirstPrimes convention, valid even for Q=0 or P²=4Q. -/
theorem divisor_product (P Q : ℤ) : Factors P (-Q) (factor P Q) := by
  intro n hn
  let K := AlgebraicClosure ℚ
  have ex : ∃ g y : K, (P:K) = g*y+y ∧ (Q:K) = g*y*y := by
    by_cases hq : Q = 0
    · exact ⟨0,P,by simp,by simp [hq]⟩
    obtain ⟨x,y,hp,ht⟩ := roots K P (-Q)
    rw [Int.cast_neg,neg_neg] at ht
    have hy : y ≠ 0 := by
      intro e
      rw [e,mul_zero] at ht
      exact hq (Int.cast_injective (α := K) (by simpa using ht.symm))
    exact ⟨x/y,y, by rw [div_mul_cancel₀ _ hy,hp], by rw [div_mul_cancel₀ _ hy,ht]⟩
  obtain ⟨g,y,hp,hq⟩ := ex
  apply Int.cast_injective (α := K)
  rw [Int.cast_prod]
  exact scaled_product hn hp hq

end FirstPrimes.CyclotomicChain
