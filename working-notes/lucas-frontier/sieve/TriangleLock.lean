import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace FirstPrimes.TriangleLock
abbrev Bit := ZMod 2

-- Expand the projected zero overlap using the two prefix functions.
theorem mixed {G : Type*} [Fintype G] (u : G → G) (f g : G → Bit)
    (h : (∑ x, (f x+g x)*(f (u x)+g (u x))) = 0) :
    (∑ x, f x*f (u x)) + (∑ x, g x*g (u x)) =
    (∑ x, f x*g (u x)) + (∑ x, g x*f (u x)) := by
  simp only [add_mul, mul_add, Finset.sum_add_distrib] at h
  have h2 : (2:Bit) = 0 := by decide
  calc
    _ = ((∑ x, f x*g (u x)) + (∑ x, g x*f (u x))) +
        ((∑ x, f x*f (u x)) + (∑ x, g x*f (u x)) +
        ((∑ x, f x*g (u x)) + (∑ x, g x*g (u x)))) := by
          ring_nf
          simp [h2]
    _ = _ := by rw [h, add_zero]

-- A multiple of M stays on the same side of bD after an error of size E.
-- v and w can be either of the perturbed distances, scaled by M.
theorem stable (M b D E k v w : ℤ)
    (avoid : ∀ i : ℤ, E < b*D-i*M ∨ E < i*M-b*D)
    (hv : k*M-E ≤ v ∧ v ≤ k*M+E)
    (hw : k*M-E ≤ w ∧ w ≤ k*M+E) :
    v ≤ b*D ↔ w ≤ b*D := by
  have h := avoid k
  omega

-- Equal counts at the three vertices plus equality of the two long-edge
-- counts upstairs force the remaining count to vanish.
theorem triangle (x y z a b c : Bit)
    (h₁ : x = a+b) (h₂ : y = a+c) (h₃ : z = b+c) (same : x = z) :
    y = 0 := by
  have hh : a = c := add_right_cancel (show a+b = c+b by rw [← h₁, same, h₃, add_comm])
  rw [h₂, hh, ← two_mul, show (2:Bit)=0 by decide, zero_mul]

#print axioms mixed
#print axioms stable
#print axioms triangle
end FirstPrimes.TriangleLock
