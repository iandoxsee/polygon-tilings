import FirstPrimes.Transfer
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Consequences of the odd multiplicity hypothesis from index 13 on. -/

namespace FirstPrimes.FibProducts
open Finset FirstPrimes.Lucas

theorem U_fib (i : ℕ) : U (1 : ℤ) 1 i = Nat.fib i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more i hi hi' => rw [U.eq_3, hi, hi', Nat.fib_add_two]; simp [add_comm]

private theorem square_even (p : ℕ) {n : ℕ} (h : IsSquare n) :
    Even (n.factorization p) := by
  obtain ⟨r,rfl⟩ := h
  rw [← sq, Nat.factorization_pow, two_smul, Finsupp.add_apply]
  exact ⟨_,rfl⟩

private theorem fresh {n : ℕ} (tail : 13 ≤ n → ∃ p : ℕ, OddAt 1 1 p n)
    (hn : 4 ≤ n) (h6 : n ≠ 6) (h12 : n ≠ 12) :
    ∃ p : ℕ, p.Prime ∧ Odd ((Nat.fib n).factorization p) ∧
      ∀ i : ℕ, 0 < i → i < n → ¬ p ∣ Nat.fib i := by
  suffices ∃ p k : ℕ, p.Prime ∧ p^(2*k+1) ∣ Nat.fib n ∧
      ¬ p^(2*k+2) ∣ Nat.fib n ∧ ∀ i ∈ Ico 1 n, ¬ p ∣ Nat.fib i by
    obtain ⟨p,k,hp,h1,h2,old⟩ := this
    have hn0 := (Nat.fib_pos.mpr (show 0 < n by omega)).ne'
    rw [hp.pow_dvd_iff_le_factorization hn0] at h1 h2
    exact ⟨p,hp,⟨k, by omega⟩,fun i hi hin => old i (mem_Ico.mpr ⟨hi,hin⟩)⟩
  by_cases big : 13 ≤ n
  · obtain ⟨p,⟨hp,_,_,old⟩,k,h1,h2⟩ := tail big
    simp only [U_fib, ← Nat.cast_pow, Int.natCast_dvd_natCast] at old h1 h2
    exact ⟨p,k,hp,h1,h2,fun i hi => old i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2⟩
  have small : n = 4 ∨ n = 5 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
  rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,0,by decide⟩
  · exact ⟨5,0,by decide⟩
  · exact ⟨13,0,by decide⟩
  · exact ⟨7,0,by decide⟩
  · exact ⟨17,0,by decide⟩
  · exact ⟨11,0,by decide⟩
  · exact ⟨89,0,by decide⟩

/-- Any index outside the five-element support would give an odd prime
exponent, by taking the largest such index. Index 12 contributes even
valuations, and 6 contributes only a power of the old prime 2. -/
theorem support_on (s : Finset ℕ) (pos : ∀ i ∈ s, 0 < i)
    (tail : ∀ n ∈ s, 13 ≤ n → ∃ p : ℕ, OddAt 1 1 p n)
    (h : IsSquare (∏ i ∈ s, Nat.fib i)) : s ⊆ {1,2,3,6,12} := by
  by_contra bad
  let t := s \ {1,2,3,6,12}
  have ht : t.Nonempty := by
    obtain ⟨i,hi,hout⟩ := not_subset.mp bad
    exact ⟨i,mem_sdiff.mpr ⟨hi,hout⟩⟩
  let n := t.max' ht
  obtain ⟨hn,ho⟩ : n ∈ s ∧ n ∉ ({1,2,3,6,12} : Finset ℕ) :=
    mem_sdiff.mp (t.max'_mem ht)
  simp only [mem_insert,mem_singleton] at ho
  have hn0 := pos n hn
  obtain ⟨p,hp,oddp,first⟩ := fresh (n:=n) (tail n hn) (by omega) (by omega) (by omega)
  have ev := square_even p h
  rw [Nat.factorization_prod_apply (fun i hi => (Nat.fib_pos.mpr (pos i hi)).ne'),
      ← sum_erase_add _ _ hn] at ev
  have er : Even (∑ i ∈ s.erase n, (Nat.fib i).factorization p) := by
    apply even_sum
    intro i hi
    obtain ⟨ine,ins⟩ := mem_erase.mp hi
    by_cases e : i = 12
    · subst i; exact square_even p (show IsSquare (Nat.fib 12) from ⟨12,by decide⟩)
    suffices ¬ p ∣ Nat.fib i by
      rw [Nat.factorization_eq_zero_of_not_dvd this]
      exact ⟨0,rfl⟩
    by_cases e6 : i = 6
    · subst i
      rw [show Nat.fib 6 = (Nat.fib 3)^3 by decide]
      exact fun hh => first 3 (by decide) (by omega) (hp.dvd_of_dvd_pow hh)
    apply first i (pos i ins)
    by_contra hle
    have hi' : i ∈ t := by
      refine mem_sdiff.mpr ⟨ins,?_⟩
      simp only [mem_insert,mem_singleton]
      omega
    have : i ≤ n := t.le_max' i hi'
    omega
  rw [Nat.even_iff] at er ev
  rw [Nat.odd_iff] at oddp
  omega

private theorem between {m n : ℕ} (lo : m*m < n) (hi : n < (m+1)*(m+1)) :
    ¬ IsSquare n := by
  rintro ⟨r,rfl⟩
  rcases le_or_gt r m with h|h
  · exact lo.not_ge (Nat.mul_self_le_mul_self h)
  · exact hi.not_ge (Nat.mul_self_le_mul_self h)

/-- Conditional classification for every finite set of positive indices.
The generator {3,6} is used as one block. The singleton blocks {1}, {2}
and {12} may be toggled independently. -/
theorem square_iff_on (s : Finset ℕ) (pos : ∀ i ∈ s, 0 < i)
    (tail : ∀ n ∈ s, 13 ≤ n → ∃ p : ℕ, OddAt 1 1 p n) :
    IsSquare (∏ i ∈ s, Nat.fib i) ↔ s ⊆ {1,2,3,6,12} ∧ (3 ∈ s ↔ 6 ∈ s) := by
  by_cases sub : s ⊆ {1,2,3,6,12}
  · have calcProd := prod_ite_mem ({1,2,3,6,12} : Finset ℕ) s Nat.fib
    rw [inter_eq_right.mpr sub] at calcProd
    rw [← calcProd, and_iff_right sub]
    simp [-prod_ite_mem, show Nat.fib 3 = 2 by decide,show Nat.fib 6 = 8 by decide,
      show Nat.fib 12 = 144 by decide]
    by_cases h3 : 3 ∈ s <;> by_cases h6 : 6 ∈ s <;> by_cases h12 : 12 ∈ s <;>
      simp [h3,h6,h12]
    · exact ⟨48, by decide⟩
    · exact ⟨4, by decide⟩
    · exact between (m:=16) (by decide) (by decide)
    · exact between (m:=1) (by decide) (by decide)
    · exact between (m:=33) (by decide) (by decide)
    · exact between (m:=2) (by decide) (by decide)
    · exact ⟨12, by decide⟩
  exact iff_of_false (fun h => sub (support_on s pos tail h)) (fun h => sub h.1)

/-- Only witnesses on the candidate index set are needed to obtain
the exact count. -/
theorem sixteen_on (S : Finset ℕ) (pos : ∀ i ∈ S, 0 < i)
    (base : ({1,2,3,6,12} : Finset ℕ) ⊆ S)
    (tail : ∀ n ∈ S, 13 ≤ n → ∃ p : ℕ, OddAt 1 1 p n) :
    ({s ∈ S.powerset | IsSquare (∏ i ∈ s, Nat.fib i)}).card = 16 := by
  have h : {s ∈ S.powerset | IsSquare (∏ i ∈ s, Nat.fib i)} =
      {s ∈ ({1,2,3,6,12} : Finset ℕ).powerset | 3 ∈ s ↔ 6 ∈ s} := by
    ext s
    simp only [mem_filter,mem_powerset]
    have local_iff (sub : s ⊆ S) :=
      square_iff_on s (fun i hi => pos i (sub hi)) (fun n hn => tail n (sub hn))
    constructor
    · rintro ⟨sub,hs⟩
      exact (local_iff sub).mp hs
    · intro hs
      have sub := Subset.trans hs.1 base
      exact ⟨sub,(local_iff sub).mpr hs⟩
  rw [h]
  decide

theorem support (tail : ∀ n : ℕ, 13 ≤ n → ∃ p : ℕ, OddAt 1 1 p n)
    (s : Finset ℕ) (pos : ∀ i ∈ s, 0 < i)
    (h : IsSquare (∏ i ∈ s, Nat.fib i)) : s ⊆ {1,2,3,6,12} :=
  support_on s pos (fun n _ => tail n) h

theorem square_iff (tail : ∀ n : ℕ, 13 ≤ n → ∃ p : ℕ, OddAt 1 1 p n)
    (s : Finset ℕ) (pos : ∀ i ∈ s, 0 < i) :
    IsSquare (∏ i ∈ s, Nat.fib i) ↔ s ⊆ {1,2,3,6,12} ∧ (3 ∈ s ↔ 6 ∈ s) :=
  square_iff_on s pos (fun n _ => tail n)

/-- The empty product is counted. The classification is on sets of
indices, so the first two Fibonacci numbers are distinct choices. -/
theorem sixteen (tail : ∀ n : ℕ, 13 ≤ n → ∃ p : ℕ, OddAt 1 1 p n)
    (N : ℕ) (bound : 12 ≤ N) :
    ({s ∈ (Icc 1 N).powerset | IsSquare (∏ i ∈ s, Nat.fib i)}).card = 16 := by
  refine sixteen_on _ (fun i hi => (mem_Icc.mp hi).1) ?_ (fun n _ => tail n)
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rw [mem_Icc]
  omega

end FirstPrimes.FibProducts
