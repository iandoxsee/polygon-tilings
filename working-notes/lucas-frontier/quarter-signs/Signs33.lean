import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Recovery31

noncomputable section
namespace Granville.Signs33
open Finset

variable {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]

def bias (χ : ι → α → ℝ) (w : α → ℝ) (i : ι) := ∑ a, χ i a * w a

/-- Orthogonality for the sign table implies weighted inversion. -/
lemma inverse (χ : ι → α → ℝ) (w : α → ℝ)
    (ortho : ∀ a b, ∑ i, χ i a * χ i b =
      if a=b then (Fintype.card ι : ℝ) else 0) (a : α) :
    ∑ i, χ i a * bias χ w i = (Fintype.card ι : ℝ) * w a := by
  simp only [bias, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,ortho]
  simp

/-- Useful even when the bounds are insufficient to force every pattern. -/
theorem energy (χ : ι → α → ℝ) (w : α → ℝ)
    (ortho : ∀ a b, ∑ i, χ i a * χ i b =
      if a=b then (Fintype.card ι : ℝ) else 0) :
    ∑ i, (bias χ w i)^2 = (Fintype.card ι : ℝ) * ∑ a, w a ^ 2 := by
  calc
    _ = ∑ i, ∑ a, w a * (χ i a * bias χ w i) := by
      apply sum_congr rfl
      intro i _
      simp_rw [← mul_assoc,mul_comm (w _),← sum_mul]
      rw [sq]
      rfl
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro a _
      rw [← mul_sum,inverse χ w ortho a]
      ring

/-- The two signs each have at most U mass. The total mass is W. -/
lemma twoCaps {p q U W : ℝ} (pq : p+q = W) (h : p ≤ U) (k : q ≤ U) :
    |p-q| ≤ 2*U-W := by
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem force [DecidableEq ι] (χ : ι → α → ℝ) (w : α → ℝ) (o : ι) {E : ℝ}
    (ortho : ∀ a b, ∑ i, χ i a * χ i b =
      if a=b then (Fintype.card ι : ℝ) else 0)
    (ones : ∀ a, χ o a = 1)
    (unit : ∀ i a, |χ i a| = 1)
    (bounds : ∀ i, i≠o → |bias χ w i| ≤ E) (a : α) :
    |(Fintype.card ι : ℝ)*w a - ∑ b, w b| ≤
       ((Fintype.card ι : ℝ)-1)*E := by
  have eq := inverse χ w ortho a
  rw [← add_sum_erase _ _ (mem_univ o),ones,one_mul,
    show bias χ w o = ∑ b, w b by simp [bias,ones]] at eq
  rw [← eq,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have h := sum_le_sum (s:=univ.erase o)
    (f:=fun i => |χ i a * bias χ w i|) (g:=fun _ => E) (by
      intro i hi
      rw [abs_mul,unit,one_mul]
      exact bounds i (mem_erase.mp hi).1)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ o),card_univ,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨o⟩),Nat.cast_one] at h
  exact h

theorem coverage {β : Type} (T : Finset β) (C : β → Finset α)
    (d : ℕ) (cap : ∀ b ∈ T, (C b).card ≤ d)
    (hit : ∀ a, ∃ b ∈ T, a ∈ C b) :
    Fintype.card α ≤ T.card * d := by
  have h : (univ : Finset α) ⊆ T.biUnion C := by
    intro a _
    exact mem_biUnion.mpr (hit a)
  rw [← card_univ]
  have t := (card_le_card h).trans (card_biUnion_le ..)
  exact t.trans ((sum_le_sum cap).trans (by simp))

omit [Fintype α] in
/-- Flip a distinguishing coordinate to cancel unequal columns. -/
theorem byFlip (χ : ι → α → ℝ) (sq : ∀ i a, χ i a * χ i a = 1)
    (flip : ∀ a b : α, a≠b → ∃ e : Equiv.Perm ι,
      ∀ i, χ (e i) a * χ (e i) b = -(χ i a * χ i b)) (a b : α) :
    ∑ i, χ i a * χ i b = if a=b then (Fintype.card ι : ℝ) else 0 := by
  by_cases h : a=b
  · subst b
    simp [sq]
  obtain ⟨e,he⟩ := flip a b h
  have eq := Equiv.sum_comp e (fun i => χ i a * χ i b)
  simp only [he, sum_neg_distrib] at eq
  simp only [h, ↓reduceIte]
  linarith

/-- A missing sign vector gives an individual contradiction. -/
theorem missing [DecidableEq ι] (χ : ι → α → ℝ) (w : α → ℝ) (o : ι) {E : ℝ}
    (ortho : ∀ a b, ∑ i, χ i a * χ i b =
      if a=b then (Fintype.card ι : ℝ) else 0)
    (ones : ∀ a, χ o a = 1)
    (unit : ∀ i a, |χ i a| = 1)
    (bounds : ∀ i, i≠o → |bias χ w i| ≤ E) (a : α)
    (gap : ((Fintype.card ι : ℝ)-1)*E < ∑ b, w b)
    (miss : w a = 0) : False := by
  have t := force χ w o ortho ones unit bounds a
  rw [miss,mul_zero,zero_sub,abs_neg] at t
  exact (not_le_of_gt gap) ((le_abs_self _).trans t)

/-- W is the mass on the free patterns. Each rational place contributes
at most d of these, and B bounds the sum of squared weights. -/
theorem places (w : α → ℝ) (free : Finset α) {β : Type} (T : Finset β)
    (C : β → Finset α) (d : ℕ) (cap : ∀ b ∈ T, (C b).card ≤ d)
    (hit : ∀ a ∈ free, ∃ b ∈ T, a ∈ C b)
    {W B : ℝ} (pos : 0 ≤ W) (mass : W ≤ ∑ a ∈ free, w a)
    (limit : ∑ a, w a ^ 2 ≤ B) :
    W^2 ≤ (T.card : ℝ)*d*B := by
  have t := Finset.sum_mul_sq_le_sq_mul_sq free (fun _ => (1:ℝ)) w
  simp only [one_mul, one_pow,sum_const,nsmul_eq_mul,mul_one] at t
  have h : free ⊆ T.biUnion C := fun a ha => mem_biUnion.mpr (hit a ha)
  have l : free.card ≤ T.card*d := by
    refine ((card_le_card h).trans (card_biUnion_le ..)).trans ?_
    exact (sum_le_sum cap).trans (by simp)
  refine ((pow_le_pow_left₀ pos mass 2).trans t).trans ?_
  apply mul_le_mul (by exact_mod_cast l) _ (by positivity) (by positivity)
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ free)
    (fun i _ _ => sq_nonneg (w i))).trans limit

#print axioms byFlip
#print axioms missing
#print axioms places
#print axioms inverse
#print axioms energy
#print axioms force
#print axioms coverage
end Granville.Signs33
