import ProjectedCollapse

namespace Granville.Projected
open Finset

/-- In the corrected even-P row each normalized factor at a test
    center is sQ times a nonzero square in the residue field. -/
theorem splitCenter {F : Type} [Field F] (a x z : F)
    (hz : z ≠ 0) (hm : z ≠ 1) (center : x = 2 ∨ x = -2)
    (hp : x = -2 → z ≠ -1) :
    ∃ v : F, v ≠ 0 ∧ a * (x-(z+z⁻¹)) / (2-(z+z⁻¹)) = a * v^2 := by
  have h : 2-(z+z⁻¹) ≠ 0 := by
    intro bad
    have eq : (z-1)^2 = 0 := by
      field_simp at bad
      linear_combination -bad
    exact hm (sub_eq_zero.mp (sq_eq_zero_iff.mp eq))
  rcases center with e|e
  · refine ⟨1,one_ne_zero,?_⟩
    rw [e,mul_div_cancel_right₀ _ h]
    ring
  · have hn : z+1 ≠ 0 := by
      intro bad
      exact hp e (by linear_combination bad)
    refine ⟨(z+1)/(z-1),div_ne_zero hn (sub_ne_zero.mpr hm),?_⟩
    rw [e,div_eq_iff h]
    field_simp [sub_ne_zero.mpr hm]
    ring

/-- An odd block preserves the square class of its common scalar. -/
theorem oddBlock {F ι : Type} [Field F] (I : Finset ι) (a : F) (v : ι → F)
    (nv : ∀ i ∈ I, v i ≠ 0) (odd : Odd I.card)
    (sq : ∃ y : F, (∏ i ∈ I, (a * (v i)^2)) = y^2) :
    ∃ y : F, a = y^2 := by
  by_cases ha : a = 0
  · exact ⟨0,by simp [ha]⟩
  obtain ⟨k,hk⟩ := odd
  obtain ⟨y,hy⟩ := sq
  rw [Finset.prod_mul_distrib,Finset.prod_const,hk,Finset.prod_pow] at hy
  have hn : (∏ i ∈ I, v i) ≠ 0 := Finset.prod_ne_zero_iff.mpr nv
  refine ⟨y / (a^k * ∏ i ∈ I, v i), ?_⟩
  rw [div_pow,←hy,pow_succ,mul_comm 2 k,pow_mul,mul_pow]
  field_simp

#print axioms splitCenter
#print axioms oddBlock
end Granville.Projected
