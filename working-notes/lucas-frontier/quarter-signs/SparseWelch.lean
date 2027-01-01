import WelchGap
import Mathlib.Combinatorics.Pigeonhole

namespace Granville
open Finset
/-- Two distinct labels with equal class and large correlation. -/
theorem sparseCorrelation {I C J : Type} [Fintype I] [Fintype C] [Fintype J]
    (label : I → C) (v : I → J → ℤ)
    (signs : ∀ i k, v i k * v i k = 1) (m : ℕ) (c : ℤ)
    (room : Fintype.card C * (m - 1) < Fintype.card I)
    (cert : (m : ℤ) * ((Fintype.card J : ℤ)^2 + ((m : ℤ)-1)*c) <
            (Fintype.card J : ℤ) * (m : ℤ)^2) :
    ∃ i j, i ≠ j ∧ label i = label j ∧ c < (∑ k, v i k * v j k)^2 := by
  classical
  obtain ⟨y,hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card label room
  let s := univ.filter (fun i => label i = y)
  have big : Fintype.card (Fin m) ≤ Fintype.card s := by
    rw [Fintype.card_fin, Fintype.card_coe]
    change m-1 < s.card at hy
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le big
  have sig : ∀ i k, v (e i).val k * v (e i).val k = 1 := fun _ _ => signs _ _
  obtain ⟨i,j,diff,h⟩ := signCorrelation (fun i => v (e i).val) sig c (by
    simpa only [Fintype.card_fin] using cert)
  have lbl (a : Fin m) : label (e a).val = y := (mem_filter.mp (e a).property).2
  exact ⟨_,_,fun eq => diff (e.injective (Subtype.ext eq)), (lbl i).trans (lbl j).symm,h⟩

#print axioms sparseCorrelation
end Granville
