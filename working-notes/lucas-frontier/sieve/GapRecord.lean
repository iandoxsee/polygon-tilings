import GapCount

/-! An energy bound on a finite coefficient list suffices for the collision. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace FirstPrimes.HeightGap

variable {r h d : ℕ} {M H D : ℝ} {P G : ℤ[X]}

def vector (x : Fin (r+1) → ℤ) := ∑ i, C (x i) * (X:ℤ[X])^i.val

theorem vector_degree (x : Fin (r+1) → ℤ) : (vector x).natDegree ≤ r := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

theorem vector_coeff (x : Fin (r+1) → ℤ) (i : Fin (r+1)) : (vector x).coeff i = x i := by
  unfold vector
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow,Fin.val_inj]
  simp

def Small (P : ℤ[X]) (r : ℕ) (M H : ℝ) : Prop :=
  P.natDegree ≤ r ∧ ∀ i ≤ r, |(P.coeff i:ℝ)| ≤ entry r M H i

def normalizedCoeff (P : ℤ[X]) (r : ℕ) (M H : ℝ) (i : ℕ) :=
  |(P.coeff i:ℝ)| / entry r M H i

def Energy (P : ℤ[X]) (r h : ℕ) (M H D : ℝ) : Prop :=
  (∑ i ∈ range (r+(h+1)), (normalizedCoeff P r M H i)^2) ≤ 2^D

def Controls (G : ℤ[X]) (r h : ℕ) (M H D : ℝ) : Prop :=
  ∀ P, Small P r M H → Energy (G*P) r h M H D

theorem entry_pos (r : ℕ) (M H : ℝ) (i : ℕ) : 0 < entry r M H i := by
  unfold entry
  positivity

theorem high_bound (he : Energy P r h M H D) (j : Fin h) :
    |(P.coeff (r+j.val+1):ℝ)| ≤ out M H D j := by
  let i := r+j.val+1
  have hi : i ∈ range (r+(h+1)) := mem_range.mpr (by unfold i;omega)
  have hh := (single_le_sum (f := fun n => (normalizedCoeff P r M H n)^2)
    (fun n _ => sq_nonneg _) hi).trans he
  have hs : ((2:ℝ)^(D/2))^2 = 2^D := by
    rw [sq,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    ring_nf
  have hu : normalizedCoeff P r M H i ≤ 2^(D/2) := by
    have hpos : 0 < (2:ℝ)^(D/2) := by positivity
    nlinarith
  have ht := (div_le_iff₀ (entry_pos r M H i)).mp hu
  apply ht.trans_eq
  unfold entry out i
  rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]
  push_cast
  congr 1
  ring

theorem collision (hc : Controls G r h M H D)
    (hy : ∀ j : Fin h, 1 ≤ out M H D j)
    (he : (∏ j : Fin h, 4*out M H D j) ≤ ∏ i : Fin (r+1), entry r M H i) :
    ∃ V : ℤ[X], V ≠ 0 ∧ Small V r M H ∧ ∀ j : Fin h, (G*V).coeff (r+j.val+1) = 0 := by
  let f := fun (u : Fin (r+1) → ℤ) (j : Fin h) => (G*vector u).coeff (r+j.val+1)
  have hf : ∀ u, (∀ i, |(u i:ℝ)| ≤ entry r M H i.val) → ∀ j, |(f u j:ℝ)| ≤ out M H D j.val := by
    intro u hu j
    apply high_bound _ j
    apply hc
    refine ⟨vector_degree u,?_⟩
    intro i hi
    let k : Fin (r+1) := ⟨i,Nat.lt_succ_of_le hi⟩
    change |((vector u).coeff k:ℝ)| ≤ _
    rw [vector_coeff]
    exact hu k
  obtain ⟨u,v,hne,hsub,hf'⟩ := pigeon (X := fun i : Fin (r+1) => entry r M H i)
    (Y := fun j : Fin h => out M H D j) (fun _ => entry_pos _ _ _ _) hy he f hf
  refine ⟨vector u-vector v,?_,⟨?_,?_⟩,?_⟩
  · intro hz
    apply hne
    ext i
    rw [←vector_coeff u i,←vector_coeff v i, sub_eq_zero.mp hz]
  · exact (natDegree_sub_le _ _).trans (max_le (vector_degree u) (vector_degree v))
  · intro i hi
    let k : Fin (r+1) := ⟨i,Nat.lt_succ_of_le hi⟩
    rw [coeff_sub,Int.cast_sub]
    change |((vector u).coeff k:ℝ) - ((vector v).coeff k:ℝ)| ≤ _
    rw [vector_coeff,vector_coeff]
    exact hsub k
  intro j
  rw [mul_sub,coeff_sub]
  exact sub_eq_zero.mpr (congrFun hf' j)

theorem bits_nonneg (r : ℕ) : 0 ≤ bits r :=
  Real.logb_nonneg (by norm_num) (by simp)

theorem ell_nonneg (hd : d ≤ r) {C ρ : ℝ} (hc : 0 ≤ C) (hp : 0 ≤ ρ) :
    0 ≤ ell d r (bits r) C ρ := by
  have hh : 0 ≤ (r:ℝ)-d := sub_nonneg.mpr (by exact_mod_cast hd)
  have hl := bits_nonneg r
  unfold ell
  positivity

theorem choose_V (hd : d ≤ r) {C ρ : ℝ} (hc : 0 ≤ C) (hp : 0 ≤ ρ)
    (hg : Controls G r (r-d) (ell d r (bits r) C ρ) (cost C ρ) (d+bits r)) :
    ∃ V : ℤ[X], V ≠ 0 ∧ Small V r (ell d r (bits r) C ρ) (cost C ρ) ∧
      ∀ j : Fin (r-d), (G*V).coeff (r+j.val+1) = 0 := by
  apply collision hg _ (count_box hd C ρ)
  intro j
  have hm := ell_nonneg hd hc hp
  have hl := bits_nonneg r
  unfold out cost
  apply Real.one_le_rpow (by norm_num)
  positivity

end FirstPrimes.HeightGap
end
