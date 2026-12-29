import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
The commuting translations in the arbitrary-support test generate a commutative
ring of characteristic two. These statements apply in that ring or its image
on a quotient. No finite period test is assumed by the algebraic lemmas.
-/

namespace FirstPrimes.ShiftProducts
open Finset
variable {R : Type*} [CommRing R]

lemma twist (two : (2:R) = 0) (x : R) (n : ℕ) : 1+x ∣ 1+x^n := by
  induction n with
  | zero =>
    rw [pow_zero,one_add_one_eq_two,two]
    exact dvd_zero _
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨1+x*z,?_⟩
    rw [pow_succ]
    linear_combination x * hz - x * two

lemma frob (two : (2:R)=0) (x : R) (n : ℕ) :
    (1+x)^(2^n) = 1+x^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_mul,pow_mul,ih]
    linear_combination x^(2^n) * two

lemma absorb {B : R} {d : ℕ} (large : 1<d) (fixed : B^d=B) (k : ℕ) :
    B^k ∣ B := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨t,rfl⟩ : ∃ t, d=t+2 := ⟨d-2,by omega⟩
    obtain ⟨z,hz⟩ := ih
    refine ⟨z*B^t,?_⟩
    calc
      B = B^(t+2) := fixed.symm
      _ = B*B*B^t := by ring
      _ = B^k*z*B*B^t := by rw [← hz]
      _ = B^(k+1)*(z*B^t) := by ring

theorem support {α β : Type*} (two : (2:R)=0) (s : Finset α) (t : Finset β)
    (x : α → R) (y : β → R) {n : ℕ} (large : 1<2^n)
    (fixY : ∀ j ∈ t, y j^(2^n)=y j)
    (cover : ∀ i ∈ s, ∃ j ∈ t, ∃ k : ℕ, x i^k=y j) :
    (∏ i ∈ s, (1+x i)) ∣ (∏ j ∈ t, (1+y j)) := by
  let B := ∏ j ∈ t, (1+y j)
  have fixed : B^(2^n) = B := by
    unfold B
    rw [← prod_pow]
    apply prod_congr rfl
    intro j hj
    rw [frob two,fixY j hj]
  apply dvd_trans _ (absorb large fixed s.card)
  rw [← prod_const]
  apply prod_dvd_prod_of_dvd
  intro i hi
  obtain ⟨j,hj,k,hk⟩ := cover i hi
  have div : (1+y j) ∣ B := dvd_prod_of_mem (fun j => 1+y j) hj
  rw [← hk] at div
  exact dvd_trans (twist two _ _) div

#print axioms support

-- In a quotient where constants and the Legendre bit vanish, the two
-- crossing equations imply this identity. A is the unknown cutoff vector.
-- Written as products in the cyclic group ring (functions in log order).
theorem eliminate (two : (2:R)=0) (S O A D I H U : R)
    (single : S*A = D*I) (paired : O*(A+D*H)=D*U) :
    D*(O*I+S*U+O*S*H)=0 := by
  linear_combination -O*single + S*paired + (D*S*U) * two

#print axioms eliminate
end FirstPrimes.ShiftProducts
