import GapQuot

/-! Converting the circle-average estimate into the normalized coefficient
hypothesis, with the same radius and scaling as the pigeonhole argument. -/
noncomputable section
open Metric Polynomial Finset
open scoped Classical
namespace FirstPrimes.HeightGap

variable {d r h : ℕ} {M H C ρ : ℝ} {P V F : ℤ[X]} {m : ℤ} {f : ℂ → ℂ}

def scale (r : ℕ) (M H : ℝ) := (2:ℝ)^(M-(r:ℝ)*H)
def rad (H : ℝ) := ((2:ℝ)^H)⁻¹

theorem scale_pos (r : ℕ) (M H : ℝ) : 0 < scale r M H := by unfold scale;positivity
theorem rad_pos (H : ℝ) : 0 < rad H := by unfold rad;positivity

theorem entry_scale (i r : ℕ) (M H : ℝ) :
    entry r M H i * rad H ^ i = scale r M H := by
  unfold entry rad scale
  rw [inv_pow,←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
    ←Real.rpow_neg (by norm_num : (0:ℝ)≤2),←Real.rpow_add (by norm_num : (0:ℝ)<2)]
  congr 1
  ring

theorem prefix_energy (P : ℤ[X]) (n r : ℕ) (M H : ℝ) :
    prefixMean P n (rad H) =
      scale r M H ^2 * ∑ i ∈ range n, normalizedCoeff P r M H i ^ 2 := by
  unfold prefixMean
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [←mul_pow,normalizedCoeff,←entry_scale i r M H]
  have hx := entry_pos r M H i
  congr 1
  field_simp

theorem prefix_small (hv : Small V r M H) :
    prefixMean V (r+1) (rad H) ≤ scale r M H ^2 * ((r:ℝ)+1) := by
  rw [prefix_energy V _ r M H]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_trans (b := ∑ _i ∈ range (r+1), (1:ℝ))
  · apply sum_le_sum
    intro i hi
    have he := entry_pos r M H i
    exact pow_le_one₀ (div_nonneg (abs_nonneg _) he.le)
      ((div_le_one he).mpr (hv.2 i (Nat.le_of_lt_succ (mem_range.mp hi))))
  simp

theorem energy_of_prefix (hv : Small V r M H)
    (he : prefixMean P (r+(h+1)) (rad H) ≤
      ((2:ℝ)^((d:ℝ)/2))^2 * prefixMean V (r+1) (rad H)) :
    Energy P r h M H (d+bits r) := by
  have h₁ := he.trans (mul_le_mul_of_nonneg_left (prefix_small hv) (sq_nonneg _))
  rw [prefix_energy P _ r M H] at h₁
  apply le_of_mul_le_mul_left _ (pow_pos (scale_pos r M H) 2)
  apply h₁.trans_eq
  rw [sq ((2:ℝ)^((d:ℝ)/2)),←Real.rpow_add (by norm_num : (0:ℝ)<2),add_halves,
    Real.rpow_add (by norm_num : (0:ℝ)<2) (d:ℝ) (bits r), bits_pow]
  ring

theorem radius_identity (hm : |(m:ℝ)| = 2^(2*C)) (ρ : ℝ) :
    ‖4*(m:ℂ)‖ * rad (cost C ρ) = ((2:ℝ)^ρ)⁻¹ := by
  have he : ‖4*(m:ℂ)‖ * (2:ℝ)^ρ = 2^(cost C ρ) := by
    have hh := q_cost hm ρ
    rw [←Complex.norm_intCast] at hh
    simpa only [Int.cast_mul,Int.cast_ofNat] using hh
  have hp : 0 < ‖4*(m:ℂ)‖ := by
    by_contra! h
    have hn := mul_nonpos_of_nonpos_of_nonneg h (by positivity : 0 ≤ (2:ℝ)^ρ)
    rw [he] at hn
    exact (by positivity : 0 < (2:ℝ)^(cost C ρ)).not_ge hn
  unfold rad
  rw [←he]
  field_simp

theorem energy_input (hf : Branch F m ((2:ℝ)^ρ)⁻¹ f)
    (hm : |(m:ℝ)| = 2^(2*C)) (hd : F.natDegree ≤ d)
    (hF : weightedSize F d (2^ρ) ≤ 2^(2*C+d+d*ρ)) (h0 : F.coeff 0 = m)
    (r : ℕ) : EnergyInput F m d r C ρ := by
  let q := 4*(m:ℂ)
  let a := rad (cost C ρ)
  have hn : m ≠ 0 := Int.cast_ne_zero.mp (abs_pos.mp (by rw [hm];positivity : 0 < |(m:ℝ)|))
  have hqa : ‖q‖ * a = ((2:ℝ)^ρ)⁻¹ := radius_identity hm ρ
  have hq : 0 < ‖q‖ := norm_pos_iff.mpr (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hn))
  have hmap (t : ℂ) (ht : ‖t‖ < a) : ‖q*t‖ < ((2:ℝ)^ρ)⁻¹ := by
    rw [norm_mul,←hqa]
    exact mul_lt_mul_of_pos_left ht hq
  have hg : DiffContOnCl ℂ (fun t => f (q*t)) (ball 0 a) := by
    have hD : Differentiable ℂ (fun t : ℂ => q*t) :=
      (differentiable_const _).mul differentiable_id
    apply hf.regular.comp hD.diffContOnCl
    intro t ht
    exact mem_ball.mpr (by rw [dist_zero_right];exact hmap t (by simpa [mem_ball] using ht))
  intro V hv
  apply energy_of_prefix hv
  apply prefix_product h0 hn _ (rad_pos _) hg _ _ _ hv.1
  · simpa using hf.one
  · intro t ht
    exact hf.square _ (hmap t ht).le
  · intro t ht
    exact branch_boundary hf hm hd hF (by rw [norm_mul,ht];exact hqa)

end FirstPrimes.HeightGap
end
