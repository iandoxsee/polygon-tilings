import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace FirstPrimes.OverlapDescent
open Finset
abbrev Bit := ZMod 2
variable {G H : Type*} [CommGroup G] [CommGroup H] [Fintype G] [Fintype H]

def overlap (f : G → Bit) (u : G) : Bit := ∑ x, f x * f (u*x)

section
variable [DecidableEq H] (π : G →* H)

def project (f : G → Bit) (y : H) : Bit := ∑ x, if π x = y then f x else 0

lemma pull (f : G → Bit) (g : H → Bit) :
    (∑ y, project π f y * g y) = ∑ x, f x * g (π x) := by
  simp only [project, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem fiber (f : G → Bit) (u : G) :
    overlap (project π f) (π u) =
      ∑ b, if π b = 1 then overlap f (u*b) else 0 := by
  unfold overlap
  rw [pull π f (fun y => project π f (π u*y))]
  have h : ∀ b, (if π b = 1 then ∑ x, f x * f (u*b*x) else 0) =
      ∑ x, if π b = 1 then f x * f (u*b*x) else 0 := by
    intro b
    by_cases hb : π b = 1 <;> simp [hb]
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  unfold project
  rw [Finset.mul_sum]
  have reindex := Equiv.sum_comp (Equiv.mulLeft (u*x)) (fun y =>
    f x * (if π y = π u * π x then f y else 0))
  rw [← reindex]
  apply Finset.sum_congr rfl
  intro b _
  simp [map_mul, mul_ite, mul_comm, mul_left_comm]

theorem law (f : G → Bit) (E : Bit) (χ : G → Bit)
    (even : (∑ b : G, if π b = 1 then (1 : Bit) else 0) = 0)
    (arith : ∀ u b, π b = 1 → overlap f (u*b) =
      overlap f u + (if π u = 1 then E else 0) * χ b) (u : G) :
    overlap (project π f) (π u) =
      (if π u = 1 then E else 0) * ∑ b, if π b = 1 then χ b else 0 := by
  rw [fiber]
  calc
    _ = ∑ b : G, ((if π b = 1 then (1 : Bit) else 0) * overlap f u +
      (if π u = 1 then E else 0) * (if π b = 1 then χ b else 0)) := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : π b = 1
        · simp [hb, arith u b hb]
        · simp [hb]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, even, zero_mul, zero_add,
        ← Finset.mul_sum]
end


-- A directed permutation edge with both ends in a prefix can be counted at
-- its larger end. A two-cycle contributes two edges.
theorem edges {X : Type*} [Fintype X] (a : X → ℕ) (f : X ≃ X)
    (moved : ∀ x, a (f x) ≠ a x) (k : ℕ) :
    (∑ x, if a x ≤ k ∧ a (f x) ≤ k then (1 : ℕ) else 0) =
      ∑ x, if a x ≤ k then
        (if a (f x) < a x then 1 else 0) +
        (if a (f.symm x) < a x then 1 else 0) else 0 := by
  let down (x : X) : ℕ := if a x ≤ k ∧ a (f x) < a x then 1 else 0
  let up (x : X) : ℕ := if a x ≤ k ∧ a (f.symm x) < a x then 1 else 0
  calc
    _ = ∑ x, (down x + up (f x)) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [down, up, Equiv.symm_apply_apply]
      have h := moved x
      split_ifs <;> omega
    _ = _ := by
      rw [Finset.sum_add_distrib, Equiv.sum_comp f up, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : a x ≤ k <;> simp [down, up, hx]

-- If an anchor has constant mixed overlap, a pointwise equality on the
-- symmetric difference forces the character values to agree.
theorem character_lock {X : Type*} [Fintype X] (F T U V : X → Bit) (c a b : Bit)
    (cu : ∑ x, F x * U x = c + a)
    (cv : ∑ x, F x * V x = c + b)
    (anchor : ∑ x, T x * U x = ∑ x, T x * V x)
    (fixed : ∀ x, F x ≠ T x → U x = V x) : a = b := by
  have e : ∑ x, (F x - T x) * U x = ∑ x, (F x - T x) * V x := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : F x = T x
    · simp [h]
    · rw [fixed x h]
  simp only [sub_mul, Finset.sum_sub_distrib, cu, cv, anchor] at e
  exact add_left_cancel (sub_left_inj.mp e)

#print axioms fiber
#print axioms law
#print axioms edges
#print axioms character_lock
end FirstPrimes.OverlapDescent
