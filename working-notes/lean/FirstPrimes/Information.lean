import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coarse observation of a finite score. Use p for the probability
and u for the derivative of log probability at a fixed parameter.
The algebra does not require normalization. -/
namespace FirstPrimes.Information
open Finset

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
noncomputable section

def full (p u : A → ℝ) : ℝ := ∑ i, p i * u i ^ 2

def part (g : A → B) (p u : A → ℝ) (b : B) : ℝ :=
  (∑ i with g i = b, p i * u i) ^ 2 / (∑ i with g i = b, p i)

def coarse (g : A → B) (p u : A → ℝ) : ℝ := ∑ b, part g p u b

def avg (g : A → B) (p u : A → ℝ) (b : B) : ℝ :=
  (∑ i with g i = b, p i * u i) / (∑ i with g i = b, p i)

theorem loss (g : A → B) (p u : A → ℝ) (hp : ∀ i, 0 < p i) :
    full p u - coarse g p u = ∑ i, p i * (u i - avg g p u (g i)) ^ 2 := by
  unfold full coarse
  rw [← sum_fiberwise univ g (fun i => p i * u i ^ 2),
      ← sum_fiberwise univ g (fun i => p i * (u i - avg g p u (g i)) ^ 2),
      ← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  let s := univ.filter (fun i => g i = b)
  let a := avg g p u b
  have expand : (∑ i ∈ s, p i * (u i - avg g p u (g i)) ^ 2) =
      (∑ i ∈ s, p i * u i ^ 2) - (∑ i ∈ s, p i * u i) * (2*a) +
        (∑ i ∈ s, p i) * a^2 := by
    rw [sum_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
    change p i * (u i - a) ^ 2 = _
    ring
  rw [expand]
  unfold part
  by_cases h : s.Nonempty
  · have hs : 0 < ∑ i ∈ s, p i := sum_pos (fun i _ => hp i) h
    change (∑ i ∈ s, p i * u i ^ 2) - (∑ i ∈ s, p i * u i) ^ 2 / (∑ i ∈ s, p i) = _
    have ha : a = (∑ i ∈ s, p i * u i) / (∑ i ∈ s, p i) := rfl
    rw [ha]
    field_simp
    ring
  · have he : s = ∅ := not_nonempty_iff_eq_empty.mp h
    change (∑ i ∈ s, p i * u i ^ 2) - (∑ i ∈ s, p i * u i) ^ 2 / (∑ i ∈ s, p i) = _
    simp [he]

theorem exact_iff (g : A → B) (p u : A → ℝ) (hp : ∀ i, 0 < p i) :
    full p u = coarse g p u ↔ ∀ i j, g i = g j → u i = u j := by
  rw [← sub_eq_zero, loss g p u hp,
    sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp i).le (sq_nonneg _))]
  constructor
  · intro h
    have hh (i : A) : u i = avg g p u (g i) := by
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (h i (mem_univ i))).resolve_left
        (hp i).ne'))
    intro i j hij
    exact (hh i).trans ((congrArg (avg g p u) hij).trans (hh j).symm)
  · intro h i _
    have e : avg g p u (g i) = u i := by
      unfold avg
      have hs : 0 < ∑ j with g j = g i, p j :=
        sum_pos (fun j _ => hp j) ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
      apply (div_eq_iff hs.ne').mpr
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [h j i (mem_filter.mp hj).2, mul_comm]
    simp [e]

/-- Each local move has representatives joining the same two observed levels. -/
theorem common_change {D : Type*} (g : A → B) (p u : A → ℝ) (hp : ∀ i, 0 < p i)
    (he : full p u = coarse g p u) (d : D → ℝ) (b c : B)
    (moves : ∀ f, ∃ i j, g i = b ∧ g j = c ∧ u j - u i = d f) :
    ∀ f f', d f = d f' := by
  intro f f'
  obtain ⟨i,j,hi,hj,hd⟩ := moves f
  obtain ⟨i',j',hi',hj',hd'⟩ := moves f'
  have h := (exact_iff g p u hp).mp he
  rw [← hd, ← hd', h i i' (hi.trans hi'.symm), h j j' (hj.trans hj'.symm)]

end
end FirstPrimes.Information
