import LucasReduction
import ChargeBound

open NumberField Module Submodule Real
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Unbounded
noncomputable section
namespace Granville

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

/-- Build the base from the root of unity alone, retaining the given ambient field. -/
theorem cyclo_base {a z : K} (hm : 0 < m) (hz : ∀ i : ℕ, z^i = 1 ↔ m ∣ i)
    (full : ⊤ ≤ Submodule.span ℚ (Set.range (products a z m))) :
    ∃ (B : IntermediateField ℚ K), finrank B K ≤ 2 ∧ finrank ℚ B ≤ 2*m ∧
      normalizedLogDiscriminant B / 2 ≤ log (2*m:ℝ) := by
  let B := IntermediateField.adjoin ℚ ({z} : Set K)
  let w : B := ⟨z,IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hw (i : ℕ) : w^i = 1 ↔ m ∣ i := by
    rw [← hz i]
    exact Subtype.ext_iff
  have iz : IsIntegral ℚ z := (int_unity hm ((hz m).mpr (dvd_refl _))).tower_top
  let sb : Small 0 0 m B := by
    refine ⟨0,w,by simp,hw,?_⟩
    intro x _
    have hx : (x : K) ∈ Algebra.adjoin ℚ ({(0:K),z} : Set K) := by
      apply Algebra.adjoin_mono (show ({z}:Set K) ⊆ {0,z} by simp)
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic]
      · exact x.property
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact iz.isAlgebraic
    let f := B.val.toLinearMap
    have eq : f '' Set.range (products 0 w m) = Set.range (products 0 z m) := by
      rw [← Set.range_comp]
      congr 1
      funext i
      obtain ⟨b,j⟩ := i
      cases b <;> simp [products,Function.comp,f,w]
    have h := span_pair (P:=0) (Q:=0) hm ((hz m).mpr (dvd_refl _))
      (show (0:K)^2 = _ by simp) hx
    rw [← eq,← Submodule.map_span] at h
    obtain ⟨y,hy,he⟩ := h
    exact (show y = x from Subtype.ext he) ▸ hy
  refine ⟨B,?_,small_degree sb,?_⟩
  · let v : Bool → K := fun i => if i then a else 1
    let S := Submodule.span B (Set.range v)
    have s : ⊤ ≤ S.restrictScalars ℚ := by
      apply full.trans
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨b,j⟩,rfl⟩
      have t : v b ∈ S := Submodule.subset_span (Set.mem_range_self _)
      have u := S.smul_mem (w^j.val) t
      change products a z m (b,j) ∈ S
      change ((↑(w^j.val) : K) * v b) ∈ S at u
      cases b <;> simpa [v,products,w,mul_comm] using u
    have st : S = ⊤ := top_unique (fun y hy => s (show y ∈ (⊤ : Submodule ℚ K) from by trivial))
    have h : finrank B S ≤ Fintype.card Bool := finrank_range_le_card _
    rw [st, finrank_top] at h
    simpa using h
  · have h := small_disc sb hm 1 le_rfl (fun v => by simp [sb])
    simpa using h

#print axioms cyclo_base
end Granville
