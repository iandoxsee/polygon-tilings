import Benchmark36
open Module Submodule
namespace Granville.Directions36

/-- A right inverse for the augmented rows certifies the separating direction
once the arithmetic has supplied the rank bound and the known rows. -/
theorem obstruction {K : Type*} [Field K] {g n : ℕ}
    (W : Submodule K (Fin g → K))
    (A B : Fin n → Fin g → K)
    (pair : ∀ i j, ∑ k, A i k * B j k = if i=j then 1 else 0)
    (limit : finrank K W < n) (inside : ∀ i, A i ∈ W) : False := by
  have li : LinearIndependent K A := by
    rw [Fintype.linearIndependent_iff]
    intro c hz j
    have point (k : Fin g) : ∑ i, c i * A i k = 0 := by
      simpa [Finset.sum_apply] using congrFun hz k
    calc
      c j = ∑ i, c i * (∑ k, A i k * B j k) := by simp [pair]
      _ = ∑ k, (∑ i, c i * A i k) * B j k := by
        simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp [point]
  have sub : span K (Set.range A) ≤ W := by
    apply span_le.mpr
    rintro x ⟨i,rfl⟩
    exact inside i
  have h := Submodule.finrank_mono sub
  rw [finrank_span_eq_card li,Fintype.card_fin] at h
  exact (not_lt.mpr h) limit

set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
abbrev K := ZMod 3
#print axioms obstruction

def A31 : Fin 6 → Fin 7 → K :=
    ![![1,1,0,2,2,1,2],
    ![2,2,2,2,0,1,2],
    ![2,2,0,0,2,1,2],
    ![1,1,2,0,0,1,2],
    ![0,1,0,1,1,0,2],
    ![0,0,0,0,0,0,1]]

def B31 : Fin 6 → Fin 7 → K :=
    ![![1,0,1,1,2,0,0],
    ![1,1,2,1,1,0,0],
    ![1,1,2,2,0,0,0],
    ![2,2,0,2,2,0,0],
    ![2,1,0,0,0,0,0],
    ![1,2,2,0,2,0,1]]

theorem check31 : ∀ i j, ∑ k, A31 i k * B31 j k = if i=j then 1 else 0 := by
  decide +kernel

theorem reject31 (W : Submodule K (Fin 7 → K)) (limit : finrank K W ≤ 5)
    (known : ∀ i : Fin 6, i ≠ 5 → A31 i ∈ W) :
    A31 5 ∉ W := by
  intro last
  apply obstruction W A31 B31 check31 (by omega)
  intro i
  by_cases h : i = 5
  · exact h.symm ▸ last
  exact known i h
#print axioms reject31

def A41 : Fin 9 → Fin 9 → K :=
    ![![0,1,0,0,1,1,2,2,0],
    ![0,0,0,0,0,0,2,1,1],
    ![2,1,2,1,2,1,1,0,0],
    ![2,1,0,2,0,1,0,1,1],
    ![2,0,1,2,0,1,1,0,2],
    ![0,2,2,2,2,1,2,2,0],
    ![0,1,0,2,0,1,0,1,1],
    ![1,0,1,0,0,1,2,1,0],
    ![0,0,0,0,0,0,0,0,1]]

def B41 : Fin 9 → Fin 9 → K :=
    ![![0,2,2,1,0,1,1,1,0],
    ![0,2,0,2,0,2,0,1,0],
    ![0,2,2,0,0,1,0,0,0],
    ![2,2,1,2,1,0,0,0,0],
    ![0,2,0,1,2,0,2,2,0],
    ![0,0,0,1,2,0,1,1,0],
    ![1,1,1,1,1,1,0,0,0],
    ![0,0,0,0,0,1,2,2,0],
    ![0,0,1,2,0,0,2,1,1]]

theorem check41 : ∀ i j, ∑ k, A41 i k * B41 j k = if i=j then 1 else 0 := by
  decide +kernel

theorem reject41 (W : Submodule K (Fin 9 → K)) (limit : finrank K W ≤ 8)
    (known : ∀ i : Fin 9, i ≠ 8 → A41 i ∈ W) :
    A41 8 ∉ W := by
  intro last
  apply obstruction W A41 B41 check41 (by omega)
  intro i
  by_cases h : i = 8
  · exact h.symm ▸ last
  exact known i h
#print axioms reject41
/-- Once the eight certified rows are present, separation is equivalent
to a strict drop from full dimension. -/
theorem iff41 (W : Submodule K (Fin 9 → K))
    (known : ∀ i : Fin 9, i ≠ 8 → A41 i ∈ W) :
    A41 8 ∉ W ↔ finrank K W ≤ 8 := by
  refine ⟨fun avoid => ?_,fun limit => reject41 W limit known⟩
  by_contra! large
  have h : W = ⊤ := Submodule.eq_of_le_of_finrank_le le_top (by
    rw [finrank_top,finrank_pi,Fintype.card_fin]
    omega)
  exact avoid (h.symm ▸ (show A41 8 ∈ (⊤ : Submodule K (Fin 9 → K)) from Submodule.mem_top))

/-- Abstract arithmetic interface. Inputs are the global dimension bound,
certified global rows, and the local Abel-logarithm implication. -/
theorem benchmark {p n g : ℕ} {P Q : ℤ} (hp : Nat.Prime p) (large : 30 < p)
    (cp : IsCoprime P Q) (nz : Q ≠ 0) (hq : 3 ∣ Q)
    (W : Submodule K (Fin g → K)) (A B : Fin n → Fin g → K)
    (pair : ∀ i j, ∑ k, A i k * B j k = if i=j then 1 else 0)
    (limit : finrank K W < n) (last : Fin n)
    (known : ∀ i, i ≠ last → A i ∈ W)
    (disc : ∀ t, Benchmark36.InDisc t → IsSquare (Benchmark36.value t p) → A last ∈ W) :
    ¬ IsSquare (LayerPrimitive.U P Q p) := by
  apply Benchmark36.reduction hp large cp nz hq
  intro t ht hy
  apply obstruction W A B pair limit
  intro i
  by_cases h : i = last
  · subst i; exact disc t ht hy
  exact known i h
#print axioms iff41
#print axioms benchmark
end Granville.Directions36
