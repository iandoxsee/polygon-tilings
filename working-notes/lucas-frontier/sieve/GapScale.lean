import GapRecord

/-! Undoing the integral change of variable and recovering weighted one-norms. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace FirstPrimes.HeightGap

variable {r h d : ℕ} {M H D R : ℝ} {P V G F : ℤ[X]} {m : ℤ}

def resynthesize (P : ℤ[X]) (r : ℕ) (q : ℤ) : ℤ[X] :=
  ∑ i ∈ range (r+1), C (P.coeff i * q^(r-i))*X^i

def weightedSize (P : ℤ[X]) (r : ℕ) (R : ℝ) :=
  ∑ i ∈ range (r+1), |(P.coeff i:ℝ)| * R^(r-i)

theorem weighted_dom (hp : P.natDegree ≤ r) (hr : 1 ≤ R) :
    size P ≤ weightedSize P r R := by
  rw [size_eq _ hp]
  exact sum_le_sum fun i _ => le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hr)

theorem synth_degree (P : ℤ[X]) (r : ℕ) (q : ℤ) : (resynthesize P r q).natDegree ≤ r := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.mp hi))

theorem synth_coeff (P : ℤ[X]) (r : ℕ) (q : ℤ) {i : ℕ} (hi : i ≤ r) :
    (resynthesize P r q).coeff i = P.coeff i * q^(r-i) := by
  unfold resynthesize
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  simp [Nat.lt_succ_of_le hi]

theorem synth_one (hp : P.natDegree ≤ r) : resynthesize P r 1 = P := by
  ext i
  rcases le_or_gt i r with hi|hi
  · simp [synth_coeff P r 1 hi]
  rw [coeff_eq_zero_of_natDegree_lt ((synth_degree _ _ _).trans_lt hi),
      coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi)]

theorem synth_ne {q : ℤ} (hq : q ≠ 0) (hp : P.natDegree ≤ r) (hne : P ≠ 0) :
    resynthesize P r q ≠ 0 := by
  intro he
  have hh := synth_coeff P r q hp
  rw [he,coeff_zero,coeff_natDegree] at hh
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hne) (pow_ne_zero _ hq) hh.symm

theorem rescale_synth (P : ℤ[X]) (r : ℕ) (m : ℤ) :
    rescale (resynthesize P r (4*m)) m = C (4*m)^r * resynthesize P r 1 := by
  unfold rescale resynthesize
  rw [Polynomial.sum_comp, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_comp,C_comp,pow_comp,X_comp,mul_pow (C (4*m)) X i,map_mul,map_pow,one_pow,mul_one]
  conv_rhs => lhs; rw [←Nat.sub_add_cancel h,pow_add]
  ring

theorem synth_order {P : ℤ[X]} (he : ∀ j : Fin h, P.coeff (r+j.val+1) = 0) :
    X^(r+(h+1)) ∣ resynthesize P r 1 - P := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_sub]
  rcases le_or_gt i r with hl|hl
  · simp [synth_coeff P r 1 hl]
  rw [coeff_eq_zero_of_natDegree_lt ((synth_degree _ _ _).trans_lt hl)]
  let j : Fin h := ⟨i-r-1,by omega⟩
  have he' := he j
  rw [show r+j.val+1=i by unfold j;dsimp;omega] at he'
  simp [he']

theorem synth_approx (F : ℤ[X]) (m : ℤ) (hv : V.natDegree ≤ r)
    (he : ∀ j : Fin h, (radical F m (r+(h+1))*V).coeff (r+j.val+1) = 0) :
    Nonempty (Approx F
      (resynthesize (radical F m (r+(h+1))*V) r (4*m))
      (resynthesize V r (4*m)) m r (r+(h+1))) := by
  obtain ⟨D,hD⟩ := synth_order he
  exact ⟨⟨_,V,D,synth_degree _ _ _,hv,rescale_synth _ _ _,
    (rescale_synth _ _ _).trans (by rw [synth_one hv]),hD⟩⟩

theorem synth_weighted (P : ℤ[X]) {q : ℤ} (hq : |(q:ℝ)| * R = 2^H) :
    weightedSize (resynthesize P r q) r R =
      2^M * ∑ i ∈ range (r+1), normalizedCoeff P r M H i := by
  unfold weightedSize
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have hl := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [synth_coeff _ _ _ hl,Int.cast_mul,Int.cast_pow,abs_mul,abs_pow,mul_assoc,←mul_pow,hq]
  have he : ((2:ℝ)^H)^(r-i) * entry r M H i = 2^M := by
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),entry,
      ←Real.rpow_add (by norm_num : (0:ℝ)<2),Nat.cast_sub hl]
    congr 1
    ring
  rw [normalizedCoeff,←he]
  have hpos := entry_pos r M H i
  field_simp

theorem bits_pow (r : ℕ) : (2:ℝ)^(bits r) = (r:ℝ)+1 :=
  Real.rpow_logb (by norm_num) (by norm_num) (by positivity)

theorem small_l1 (hp : Small P r M H) :
    (∑ i ∈ range (r+1), normalizedCoeff P r M H i) ≤ (2:ℝ)^(bits r) := by
  apply le_trans (b := ∑ _i ∈ range (r+1), (1:ℝ))
  · apply sum_le_sum
    intro i hi
    exact (div_le_one (entry_pos _ _ _ _)).mpr (hp.2 i (Nat.le_of_lt_succ (mem_range.mp hi)))
  simp [bits_pow]

theorem energy_l1 (he : Energy P r h M H (d+bits r)) :
    (∑ i ∈ range (r+1), normalizedCoeff P r M H i) ≤ (2:ℝ)^(bits r + (d:ℝ)/2) := by
  let f := normalizedCoeff P r M H
  have ht : (∑ i ∈ range (r+1), f i ^ 2) ≤ (2:ℝ)^((d:ℝ)+bits r) :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (show r+1 ≤ r+(h+1) by omega))
      (fun i _ _ => sq_nonneg _)).trans he
  have hh := sum_mul_sq_le_sq_mul_sq (range (r+1)) (fun _ => (1:ℝ)) f
  simp only [one_pow,one_mul,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have heq : ((r:ℝ)+1) * 2^((d:ℝ)+bits r) = ((2:ℝ)^(bits r + (d:ℝ)/2))^2 := by
    rw [←bits_pow r,sq,←Real.rpow_add (by norm_num : (0:ℝ)<2),
      ←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  rw [heq] at hu
  exact le_of_sq_le_sq hu (by positivity)

end FirstPrimes.HeightGap
end
