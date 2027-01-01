import MovingFace
open Finset
namespace Granville

/-- v encodes the square classes of the ratios and an extra parity bit.
    A vanishing sum forces a square at all finite test positions. -/
theorem localDimension {V : Type} [AddCommGroup V] [Fintype V]
    (v : ℕ → V) (two : ∀ x : V, x + x = 0)
    (I T : Finset ℕ) (f : Finset ℕ → ℕ → ℤ) (cost : ℤ)
    (bound : ∀ J ⊆ I, J.Nonempty → ∑ x ∈ T, f J x ≤ cost)
    (square : ∀ J ⊆ I, (∑ i ∈ J, v i) = 0 → ∀ x ∈ T, f J x = 0 ∨ f J x = 1)
    (few : ∀ J ⊆ I, cost + (T.filter (fun x => f J x = 0)).card < (T.card:ℤ)) :
    2^I.card ≤ Fintype.card V := by
  have independent (J : Finset ℕ) (sub : J ⊆ I) (e : (∑ i ∈ J, v i) = 0) : J = ∅ := by
    by_contra h
    have a := bound J sub (Finset.nonempty_iff_ne_empty.mpr h)
    have t : (∑ x ∈ T, f J x) + (T.filter (fun x => f J x = 0)).card = (T.card:ℤ) := by
      calc
        _ = ∑ x ∈ T, (f J x + if f J x = 0 then 1 else 0) := by
          rw [Finset.sum_add_distrib,←Finset.sum_filter]; simp
        _ = ∑ _ ∈ T, (1:ℤ) := by
          apply Finset.sum_congr rfl
          intro x hx
          rcases square J sub e x hx with h0|h1 <;> simp [*]
        _ = _ := by simp
    have b := few J sub
    omega
  let g (J : Finset ℕ) := ∑ i ∈ J, v i
  suffices Set.InjOn g (↑I.powerset) by
    simpa using Finset.card_le_card_of_injOn (t := (univ : Finset V)) g
      (fun _ _ => mem_univ _) this
  intro A ha B hb eq
  have s := Finset.mem_powerset.mp ha
  have t := Finset.mem_powerset.mp hb
  change g A = g B at eq
  have d : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_sdiff]
    tauto
  have u : (A \ B) ∪ (B \ A) ⊆ I := by
    intro i hi
    simp only [mem_union,mem_sdiff] at hi
    exact hi.elim (fun h => s h.1) (fun h => t h.1)
  have e : g ((A \ B) ∪ (B \ A)) = 0 := by
    have step (C D : Finset ℕ) : g (C \ D) + g (C ∩ D) = g C := by
      unfold g
      rw [← sum_union (by simp [Finset.disjoint_left]; tauto),sdiff_union_inter]
    have l := step A B
    have r := step B A
    rw [inter_comm] at r
    rw [eq,← r] at l
    unfold g
    rw [sum_union d]
    exact (congrArg (· + g (B \ A)) (add_right_cancel l)).trans (two _)
  have z := independent _ u e
  ext i
  have h : i ∉ (A \ B) ∪ (B \ A) := by rw [z]; simp
  simp only [mem_union,mem_sdiff] at h
  tauto

#print axioms localDimension
end Granville
