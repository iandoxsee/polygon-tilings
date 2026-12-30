import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.ZMod.Basic

/-! Turning a signature into relations without assuming an odd class number.
Ian Doxsee used Astra 6.3 extensively. The finite-place and class-field
inputs are hypotheses. The action on characters is contragredient. -/
namespace FirstPrimes.NarrowSigns

variable {G : Type*} [CommGroup G] [Fintype G]
variable {V C : Type*} [AddCommGroup V] [AddCommGroup C]

/-- T acts on square classes and U on ordinary classes. b = 1 records
a negative unit conjugate. The arithmetic inputs are the real sign
pairings, the polarization relation and detection on the positive part. -/
theorem twice
    (T : G → V →+ V) (U : G → C →+ C) (b : G → ZMod 2)
    (sign : G → V →+ ZMod 2) (artin : V →+ (C →+ ZMod 2))
    (shift : ∀ i j v, sign i (T j v) = sign (i*j) v)
    (dual : ∀ j v c, (∀ i, sign i v = 0) → artin (T j v) c = artin v (U j⁻¹ c))
    (detect : ∀ v, (∀ i, sign i v = 0) → (∀ c, artin v c = 0) → v = 0)
    (polar : ∀ c, ∑ j : G, (b j).val • U j⁻¹ c = 0)
    (v : V) (hilbert : ∀ i, ∑ j : G, (b j).val • sign (i*j) v = 0) :
    ∑ j : G, (b j).val • T j (∑ k : G, (b k).val • T k v) = 0 := by
  let w := ∑ k : G, (b k).val • T k v
  have hw (i : G) : sign i w = 0 := by
    simp only [w, map_sum, map_nsmul, shift]
    exact hilbert i
  apply detect
  · intro i
    change sign i (∑ j : G, (b j).val • T j w) = 0
    simp only [map_sum, map_nsmul, shift, hw, smul_zero, Finset.sum_const_zero]
  · intro c
    change artin (∑ j : G, (b j).val • T j w) c = 0
    rw [map_sum, AddMonoidHom.finset_sum_apply]
    simp only [map_nsmul, AddMonoidHom.nsmul_apply, fun j => dual j w c hw]
    rw [← Finset.sum_congr rfl (fun j _ => map_nsmul (artin w) (b j).val (U j⁻¹ c)),
        ← map_sum, polar, map_zero]

#print axioms twice
omit [CommGroup G] [Fintype G] in
/-- An invariant local sign in additive notation vanishes on the
Frobenius difference, including after commuting differences. -/
theorem cancel (T : G → V →+ V) (L : V →+ ZMod 2)
    (g : G) (fixed : ∀ x, L (T g x) = L x)
    (a : V →+ V) (commute : ∀ x, a (T g x) = T g (a x)) (x : V) :
    L (a (x + T g x)) = 0 := by
  rw [map_add, commute, map_add, fixed, ← two_smul (ZMod 2) (L (a x))]
  rw [show (2 : ZMod 2) = 0 by decide, zero_smul]
#print axioms cancel
end FirstPrimes.NarrowSigns
