import MovingFace

namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m l q p w : ℕ} {s : List ℕ}

open Finset

def optionValue (b : Bool × Bool) (q : ℕ) : ℤ :=
  let u : ℤ := if b.1 then q else 1
  if b.2 then -u else u

lemma optionsCover {t : ℤ} (h : t ∈ fourSigns q) :
    ∃ b, optionValue b q = t := by
  simp only [fourSigns,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨(false,false),rfl⟩
  · exact ⟨(false,true),rfl⟩
  · exact ⟨(true,false),rfl⟩
  · exact ⟨(true,true),rfl⟩

/-- Deterministic second moment for a collection of tests. The bound uses
    all points of I, even if the exceptional set E consists only of primes. -/
theorem simultaneousMoment {ι : Type} (B : Finset ι) (I E L : Finset ℕ)
    (sub : E ⊆ I) (f : ι → ℕ → ℕ → ℝ)
    (miss : ∀ x ∈ E, ∃ b ∈ B, ∀ l ∈ L, f b l x = 1) :
    (E.card:ℝ) * (L.card:ℝ)^2 ≤
      ∑ b ∈ B, ∑ i ∈ L, ∑ j ∈ L, ∑ x ∈ I, f b i x * f b j x := by
  let A (x : ℕ) (b : ι) := (∑ i ∈ L, f b i x)^2
  have pos (x : ℕ) (b : ι) : 0 ≤ A x b := sq_nonneg _
  calc
    _ = ∑ _x ∈ E, (L.card:ℝ)^2 := by simp
    _ ≤ ∑ x ∈ E, ∑ b ∈ B, A x b := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨b,hb,e⟩ := miss x hx
      have a : A x b = (L.card:ℝ)^2 := by unfold A; rw [sum_congr rfl e]; simp
      rw [← a]
      exact single_le_sum (f:=A x) (fun b _ => pos x b) hb
    _ ≤ ∑ x ∈ I, ∑ b ∈ B, A x b := by
      exact sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => sum_nonneg (fun b _ => pos x b))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      simp only [A,sq,sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

#print axioms simultaneousMoment
end Granville
