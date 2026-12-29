import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-- If every point has another point on each specified line through it,
the support must be larger than the set of directions, or empty. -/
theorem sparse_lines {K : Type*} [Field K] [DecidableEq K]
    (A : Finset (K × K)) (H : Finset K)
    (bound : A.card ≤ H.card)
    (paired : ∀ x ∈ A, ∀ a ∈ H, ∃ y ∈ A, y ≠ x ∧
      x.1 + a * x.2 = y.1 + a * y.2) : A = ∅ := by
  by_contra h
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr h
  choose f hf using fun a : ↥H => paired x hx a.val a.property
  have inj : Function.Injective f := by
    intro i j he
    have p := (hf i).2.2
    have q := (hf j).2.2
    rw [← he] at q
    have yn : x.2 - (f i).2 ≠ 0 := by
      intro e
      have hy := sub_eq_zero.mp e
      rw [hy] at p
      exact (hf i).2.1 (Prod.ext (add_right_cancel p).symm hy.symm)
    apply Subtype.ext
    apply mul_right_cancel₀ yn
    rw [mul_sub, mul_sub]
    exact (sub_eq_sub_iff_add_eq_add.mpr (by
      calc
        _ = x.1 + i.val * x.2 + j.val * (f i).2 - x.1 := by ring
        _ = _ := by rw [p]; rw [show j.val * x.2 = (f i).1 + j.val * (f i).2 - x.1 from eq_sub_of_add_eq' q]; ring))
  have hsub : Finset.univ.image f ⊆ A.erase x := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_erase.mpr ⟨(hf i).2.1,(hf i).1⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe] at hc
  exact (not_lt_of_ge (bound.trans hc)) (Finset.card_erase_lt_of_mem hx)

#print axioms sparse_lines
