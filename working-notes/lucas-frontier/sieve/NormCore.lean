import NormSquare
import NormDigit
import CycloPlaces

/-! The middle coefficient of the first splitting can disappear modulo two.
Instead read the next coefficient of the norm. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.NormCore
open Finset
variable {R ι : Type} [CommRing R] [IsDomain R] [Fintype ι]

theorem center (w : ι → R) {W : ℤ} (hw : ∀ j, w j ^ 2 = (W:R))
    (one : (8:ℤ) ∣ W-1) (ev : Even (Fintype.card ι)) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ (8:R) ∣ (∏ j, w j)-(s:R) := by
  obtain ⟨k,hk⟩ := ev
  have sq : (∏ j, w j)^2 = ((W:R)^k)^2 := by
    rw [← prod_pow]
    simp only [hw,prod_const,card_univ,hk,pow_add,pow_two]
  have div : (8:R) ∣ (W:R)^k-1 := by
    have h : (8:R) ∣ (W:R)-1 := by
      obtain ⟨u,e⟩ := one
      refine ⟨u,?_⟩
      simpa using congrArg (fun z : ℤ => (z:R)) e
    exact h.trans (sub_one_dvd_pow_sub_one _ _)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with p|p
  · exact ⟨1,Or.inl rfl,by simpa only [p,Int.cast_one] using div⟩
  · refine ⟨-1,Or.inr rfl,?_⟩
    rw [p,Int.cast_neg,Int.cast_one,←neg_sub_neg,neg_neg,neg_neg]
    simpa using div.neg_right

omit [IsDomain R] in
theorem odd_trace (x t : ι → R) (cong : ∀ j, (2:R) ∣ x j-t j)
    (trace : (∑ j, t j) = 1 ∨ (∑ j, t j) = -1) :
    (2:R) ∣ (∑ j, x j)-1 := by
  have d := Finset.dvd_sum (s:=univ) (f:=fun j => x j - t j) (fun j _ => cong j)
  rw [sum_sub_distrib] at d
  rcases trace with h|h
  · rwa [h] at d
  rw [h] at d
  convert dvd_sub d (dvd_refl (2:R)) using 1
  ring
end FirstPrimes.NormCore
