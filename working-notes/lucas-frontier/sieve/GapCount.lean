import GapBridge

/-! Counting the integral coefficient choices and the possible high coefficients. -/
noncomputable section
open Finset
open scoped Classical
namespace FirstPrimes.HeightGap

def inputs (x : ℝ) := Icc (0:ℤ) ⌊x⌋
def outputs (x : ℝ) := Icc (-⌊x⌋) ⌊x⌋

theorem cast_toNat_real {a : ℤ} (ha : 0 ≤ a) : (a.toNat:ℝ) = a := by
  exact_mod_cast Int.toNat_of_nonneg ha

theorem input_lower {x : ℝ} (hx : 0 ≤ x) : x < (#(inputs x):ℝ) := by
  have h := Int.floor_nonneg.mpr hx
  rw [inputs,Int.card_Icc,cast_toNat_real (by omega)]
  push_cast
  linarith [Int.lt_floor_add_one x]

theorem output_upper {x : ℝ} (hx : 1 ≤ x) : (#(outputs x):ℝ) ≤ 4*x := by
  have h := Int.floor_nonneg.mpr (zero_le_one.trans hx)
  rw [outputs,Int.card_Icc,cast_toNat_real (by omega)]
  push_cast
  linarith [Int.floor_le x]

theorem input_bounds {x : ℝ} {a : ℤ} (ha : a ∈ inputs x) : 0 ≤ (a:ℝ) ∧ (a:ℝ) ≤ x := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp ha
  exact ⟨by exact_mod_cast hl, (Int.cast_le.mpr hu).trans (Int.floor_le x)⟩

theorem output_mem {x : ℝ} {a : ℤ} (ha : |(a:ℝ)| ≤ x) : a ∈ outputs x := by
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  apply mem_Icc.mpr
  refine ⟨neg_le.mp (Int.le_floor.mpr ?_), Int.le_floor.mpr hu⟩
  rw [Int.cast_neg]
  linarith

theorem pigeon {r h : ℕ} {X : Fin (r+1) → ℝ} {Y : Fin h → ℝ}
    (hx : ∀ i, 0 < X i) (hy : ∀ j, 1 ≤ Y j)
    (he : (∏ j, 4*Y j) ≤ ∏ i, X i) (f : (Fin (r+1) → ℤ) → Fin h → ℤ)
    (hf : ∀ u, (∀ i, |(u i:ℝ)| ≤ X i) → ∀ j, |(f u j:ℝ)| ≤ Y j) :
    ∃ u v, u ≠ v ∧ (∀ i, |(u i:ℝ)-(v i:ℝ)| ≤ X i) ∧ f u = f v := by
  let A := ∀ i, ↥(inputs (X i))
  let B := ∀ j, ↥(outputs (Y j))
  have h₁ : (Fintype.card B:ℝ) ≤ ∏ j, 4*Y j := by
    simp only [B,Fintype.card_pi,Fintype.card_coe,Nat.cast_prod]
    exact prod_le_prod (fun j _ => Nat.cast_nonneg _) (fun j _ => output_upper (hy j))
  have h₂ : (∏ i, X i) < (Fintype.card A:ℝ) := by
    simp only [A,Fintype.card_pi,Fintype.card_coe,Nat.cast_prod]
    exact prod_lt_prod_of_nonempty (fun i _ => hx i) (fun i _ => input_lower (hx i).le)
      univ_nonempty
  have hcard : Fintype.card B < Fintype.card A := by exact_mod_cast ((h₁.trans he).trans_lt h₂)
  let u : A → Fin (r+1) → ℤ := fun z i => z i
  have hbound (z : A) (i : Fin (r+1)) : 0 ≤ (u z i:ℝ) ∧ (u z i:ℝ) ≤ X i :=
    input_bounds (z i).property
  have hu (z : A) (i : Fin (r+1)) : |(u z i:ℝ)| ≤ X i := by
    rw [abs_of_nonneg (hbound z i).1]
    exact (hbound z i).2
  let g : A → B := fun z j => ⟨f (u z) j,output_mem (hf _ (hu z) j)⟩
  obtain ⟨z,w,hne,hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  refine ⟨u z,u w,?_,?_,?_⟩
  · intro h
    exact hne (funext fun i => Subtype.ext (congrFun h i))
  · intro i
    rw [abs_le]
    constructor <;> linarith [hbound z i,hbound w i]
  exact funext fun j => congrArg Subtype.val (congrFun hg j)

def entry (r : ℕ) (M H : ℝ) (i : ℕ) : ℝ := 2^(M+((i:ℝ)-r)*H)
def out (M H D : ℝ) (j : ℕ) : ℝ := 2^(M+((j:ℝ)+1)*H+D/2)
def cost (C ρ : ℝ) := 2+2*C+ρ

theorem sum_fin_real (n : ℕ) : ∑ i : Fin n, (i.val:ℝ) = (n:ℝ)*(n-1:ℝ)/2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem count_exponents {d r : ℕ} (hd : d ≤ r) (C ρ : ℝ)
    (M H D : ℝ) (hm : M = ell d r (bits r) C ρ)
    (hh : H = cost C ρ) (hD : D = d + bits r) :
    (∑ j : Fin (r-d), (2+(M+((j.val:ℝ)+1)*H+D/2))) =
      ∑ i : Fin (r+1), (M+((i.val:ℝ)-r)*H) := by
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.sum_mul,sum_sub_distrib,sum_fin_real,Nat.cast_sub hd,Nat.cast_add,Nat.cast_one]
  rw [hm,hh,hD]
  unfold ell cost
  field_simp
  ring

theorem count_box {d r : ℕ} (hd : d ≤ r) (C ρ : ℝ) :
    (∏ j : Fin (r-d), 4*out (ell d r (bits r) C ρ) (cost C ρ) (d+bits r) j) ≤
      ∏ i : Fin (r+1), entry r (ell d r (bits r) C ρ) (cost C ρ) i := by
  have he := count_exponents hd C ρ _ _ _ rfl rfl rfl
  have he' := congrArg (fun t : ℝ => (2:ℝ)^t) he
  dsimp only at he'
  rw [Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2),Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)] at he'
  apply le_of_eq
  unfold entry out
  rw [← he']
  apply prod_congr rfl
  intro i _
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2) 2]
  norm_num

end FirstPrimes.HeightGap
end
