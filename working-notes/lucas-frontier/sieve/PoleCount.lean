import FourierFilter
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring

/-! Clearing the denominators after the Fourier filter. A single isolated
pole certifies a nonzero numerator, even if other poles coincide.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.PoleCount
open Polynomial Finset FourierFilter
variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]

noncomputable def top (v : K[X]) := v^7 + v^6 + v^4 + 1
noncomputable def clear (s : Finset ι) (v : ι → K[X]) : K[X] :=
  ∑ i ∈ s, top (v i) * ∏ j ∈ s.erase i, (v j)^8

theorem degree_bound (s : Finset ι) (v : ι → K[X]) :
    (clear s v).natDegree ≤ 8 * ∑ i ∈ s, (v i).natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have ht : (top (v i)).natDegree ≤ 8 * (v i).natDegree := by
    unfold top
    repeat' apply natDegree_add_le_of_degree_le
    all_goals simp only [natDegree_pow, natDegree_one]; omega
  refine (natDegree_mul_le.trans (Nat.add_le_add ht (natDegree_prod_le _ _))).trans ?_
  simp only [natDegree_pow, ← Finset.mul_sum]
  rw [← sum_erase_add s _ hi, mul_add, add_comm]

theorem pole (s : Finset ι) (v : ι → K[X]) (w : K) (i : ι) (hi : i ∈ s)
    (hv : ∀ j ∈ s, (v j).eval w = 0 ↔ j = i) : clear s v ≠ 0 := by
  have nn : (clear s v).eval w ≠ 0 := by
    rw [clear, eval_finset_sum, sum_eq_single_of_mem i hi]
    · rw [eval_mul, top, eval_add, eval_add, eval_add, eval_one, eval_pow,
        eval_pow, eval_pow, (hv i hi).mpr rfl, eval_prod]
      simp
      apply prod_ne_zero_iff.mpr
      intro j hj
      exact pow_ne_zero _ (mt (hv j (mem_erase.mp hj).2).mp (mem_erase.mp hj).1)
    · intro j _ ne
      rw [eval_mul, eval_prod, prod_eq_zero (mem_erase.mpr ⟨Ne.symm ne, hi⟩), mul_zero]
      rw [eval_pow, (hv i hi).mpr rfl]; simp
  intro e
  exact nn (by rw [e, eval_zero])

def signal (a : K) : K := a⁻¹ + (a⁻¹)^2 + (a⁻¹)^4 + (a⁻¹)^8

theorem clear_eval (s : Finset ι) (v : ι → K[X]) (x : K)
    (hv : ∀ i ∈ s, (v i).eval x ≠ 0)
    (hs : ∑ i ∈ s, signal ((v i).eval x) = 0) :
    (clear s v).eval x = 0 := by
  rw [clear, eval_finset_sum]
  refine Eq.trans (b := (∑ i ∈ s, signal ((v i).eval x)) *
      ∏ i ∈ s, ((v i).eval x)^8) ?_ (by rw [hs, zero_mul])
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [eval_mul, eval_prod, ← prod_erase_mul s _ hi]
  simp only [eval_pow, top, eval_add, eval_one]
  have aux (a : K) (h : a ≠ 0) : signal a * a^8 = a^7 + a^6 + a^4 + 1 := by
    unfold signal
    field_simp
  rw [← aux _ (hv i hi)]
  ring

theorem count {β : Type*} [Fintype β] (s : Finset ι) (v : ι → K[X])
    (w : K) (i : ι) (hi : i ∈ s) (hw : ∀ j ∈ s, (v j).eval w = 0 ↔ j = i)
    (f : β → K) (inj : Function.Injective f)
    (hv : ∀ x, ∀ j ∈ s, (v j).eval (f x) ≠ 0)
    (hs : ∀ x, ∑ j ∈ s, signal ((v j).eval (f x)) = 0) :
    Fintype.card β ≤ 8 * ∑ j ∈ s, (v j).natDegree := by
  apply le_trans _ (degree_bound s v)
  by_contra! h
  exact pole s v w i hi hw
    ((clear s v).eq_zero_of_natDegree_lt_card_of_eval_eq_zero inj
      (fun x => clear_eval s v _ (hv x) (hs x)) h)

#print axioms count
end FirstPrimes.PoleCount
