import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-! The two-sheet contradiction of odd-phase.md.

Work after evaluation at a nontrivial field component in characteristic
two. A pair represents a + b τ with τ² = 1. The Y rows have already
been reversed. The arithmetic giving the projected identities remains
an input. Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.OddPhase
open Finset

variable {F : Type*} [Field F] [CharP F 2]

omit [CharP F 2] in
/-- The relation for the first row at two sample levels implies
the corresponding relation for its companion. -/
theorem companion {f m f' m' d d' t p : F}
    (pair : f + m = t*d) (pair' : f' + m' = t*d')
    (base : f' = p*f) (twice : d' = p*d) : m' = p*m := by
  apply add_left_cancel (a := f')
  rw [pair',twice,base,← mul_add,pair]
  ring

/-- Coefficients of A Y (1+g) in the basis 1,τ. -/
def paired (A Y : F × F) (g : F) : Prop :=
  (A.1*Y.1 + A.2*Y.2) * (1+g) = 0 ∧
  (A.1*Y.2 + A.2*Y.1) * (1+g) = 0

/-- A nonzero projection of A to τ=1 makes multiplication by A
injective even though the two-sheet ring has nilpotents. -/
theorem cancel {A Y : F × F} {g : F}
    (hg : g ≠ 1) (hA : A.1+A.2 ≠ 0) (eq : paired A Y g) :
    Y.1 = 0 ∧ Y.2 = 0 := by
  have gn : 1+g ≠ 0 := fun h => hg (CharTwo.add_eq_zero.mp h).symm
  have h₀ := (mul_eq_zero.mp eq.1).resolve_right gn
  have h₁ := (mul_eq_zero.mp eq.2).resolve_right gn
  have h : (A.1+A.2)*(Y.1+Y.2) = 0 := by
    rw [show (A.1+A.2)*(Y.1+Y.2) =
      (A.1*Y.1 + A.2*Y.2) + (A.1*Y.2 + A.2*Y.1) by ring,h₀,h₁,zero_add]
  have he : Y.1 = Y.2 := CharTwo.add_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hA)
  rw [he,← add_mul] at h₀
  exact ⟨he.trans ((mul_eq_zero.mp h₀).resolve_left hA), (mul_eq_zero.mp h₀).resolve_left hA⟩

variable {ι : Type*}

/-- Binary Möbius sum over the divisors of a nonempty squarefree
support. The sine row relation converts the sum into a product. -/
theorem endpoint (s : Finset ι) (hs : s.Nonempty) (h : ι → F)
    (R : Finset ι → F) (h₂ h₃ R₃ : F)
    (sine : ∀ t ∈ s.powerset, (1+h₃)*R t = (1 + ∏ i ∈ t, h i)*R₃) :
    (1+h₃) * (h₂ * ∑ t ∈ s.powerset, R t) =
      h₂ * (∏ i ∈ s, (1+h i)) * R₃ := by
  have zero : (∑ _t ∈ s.powerset, (1:F)) = 0 := by
    have hzero := prod_one_add (f := fun _ : ι => (1:F)) s
    simpa only [CharTwo.add_self_eq_zero, prod_const_one, prod_const, zero_pow
      (card_pos.mpr hs).ne'] using hzero.symm
  rw [mul_left_comm, mul_sum (s := s.powerset) (a := 1+h₃), sum_congr rfl sine,
    ← sum_mul, sum_add_distrib, zero, zero_add, ← prod_one_add, mul_assoc]

/-- A and B are the two Z signature rows. The two comparisons force
both reversed rows Y and Z to vanish. Their sum, the same on each
sheet, cannot vanish by the endpoint formula. Only one sheet of the
endpoint identity is needed. -/
theorem impossible (s : Finset ι) (hs : s.Nonempty) (h : ι → F)
    (R : Finset ι → F) (h₂ h₃ R₃ : F)
    (sine : ∀ t ∈ s.powerset, (1+h₃)*R t = (1 + ∏ i ∈ t, h i)*R₃)
    (hn : ∀ i ∈ s, h i ≠ 1) (ht : h₂ ≠ 0) (hr : R₃ ≠ 0)
    {A B Y Z : F × F} {g p f m f' m' d d' t : F}
    (hg : g ≠ 1) (hp : p ≠ 1) (hf : f ≠ 0) (hm : m ≠ 0)
    (pair : f + m = t*d) (pair' : f' + m' = t*d')
    (base : f' = p*f) (twice : d' = p*d)
    (ha : A.1+A.2 = f + f') (hb : B.1+B.2 = m + m')
    (hy : paired A Y g) (hz : paired B Z g)
    (ref : Y.1+Z.1 = h₂ * ∑ t ∈ s.powerset, R t) :
    False := by
  have np : 1+p ≠ 0 := fun e => hp (CharTwo.add_eq_zero.mp e).symm
  rw [base, ← one_add_mul] at ha
  rw [companion pair pair' base twice, ← one_add_mul] at hb
  have y := cancel hg (ha.symm ▸ mul_ne_zero np hf : A.1+A.2 ≠ 0) hy
  have z := cancel hg (hb.symm ▸ mul_ne_zero np hm : B.1+B.2 ≠ 0) hz
  have eq := endpoint s hs h R h₂ h₃ R₃ sine
  rw [← ref,y.1,z.1,zero_add,mul_zero] at eq
  have hprod : (∏ i ∈ s, (1+h i)) ≠ 0 := prod_ne_zero_iff.mpr fun i hi e =>
    hn i hi (CharTwo.add_eq_zero.mp e).symm
  exact mul_ne_zero (mul_ne_zero ht hprod) hr eq.symm

#print axioms companion
#print axioms cancel
#print axioms endpoint
#print axioms impossible

end FirstPrimes.OddPhase
