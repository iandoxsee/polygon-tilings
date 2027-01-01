import CollapseHeight

namespace Granville
open Finset

private theorem gramTrace {I J : Type} [Fintype I] [Fintype J] (v : I → J → ℤ) :
    (∑ i, ∑ j, (∑ k, v i k * v j k)^2) =
    ∑ k, ∑ l, (∑ i, v i k * v i l)^2 := by
  simp only [sq, sum_mul, mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext k
    arg 2
    ext i
    rw [sum_comm]
  conv_lhs =>
    arg 2
    ext k
    rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- A strict numerical certificate for a large off-diagonal sign correlation. -/
theorem signCorrelation {I J : Type} [Fintype I] [Fintype J] (v : I → J → ℤ)
    (signs : ∀ i k, v i k * v i k = 1) (c : ℤ)
    (cert : (Fintype.card I : ℤ) * ((Fintype.card J : ℤ)^2 +
              (Fintype.card I - 1 : ℤ) * c) <
            (Fintype.card J : ℤ) * (Fintype.card I : ℤ)^2) :
    ∃ i j, i ≠ j ∧ c < (∑ k, v i k * v j k)^2 := by
  classical
  by_contra! h
  apply cert.not_ge
  calc
    _ = ∑ _k : J, (Fintype.card I : ℤ)^2 := by simp
    _ ≤ ∑ k, ∑ l, (∑ i, v i k * v i l)^2 := by
      apply sum_le_sum
      intro k _
      simpa [signs] using (single_le_sum
        (f := fun l => (∑ i, v i k * v i l)^2)
        (fun _ _ => sq_nonneg _) (mem_univ k))
    _ = ∑ i, ∑ j, (∑ k, v i k * v j k)^2 := (gramTrace v).symm
    _ ≤ ∑ _i : I, ((Fintype.card J : ℤ)^2 + (Fintype.card I - 1 : ℤ)*c) := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ j : I, (if i = j then (Fintype.card J : ℤ)^2 - c else 0) + ∑ _j : I, c := by
          rw [← sum_add_distrib]
          apply sum_le_sum
          intro j _
          by_cases e : i=j
          · subst j
            simp [signs]
          · simpa [e] using h i j e
        _ = _ := by simp; ring
    _ = _ := by simp

#print axioms signCorrelation
end Granville
