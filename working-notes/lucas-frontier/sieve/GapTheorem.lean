import GapRoots
import GapLinear

/-! Square values of integer polynomials over arbitrary number fields.
Heights are in bits. No analytic, approximation or place estimate is assumed. -/
noncomputable section
open NumberField Polynomial Finset
open scoped Classical
namespace FirstPrimes.HeightGap
variable {K : Type*} [Field K] [NumberField K]
variable {z c y : K} {F : ℤ[X]} {m : ℤ} {C ρ : ℝ} {d : ℕ}

theorem high_degree (hz : z ≠ 0) (hd : 2 ≤ d) (hf : F.natDegree ≤ d)
    (ho : HasOddRoot F) (hm : F.coeff 0 = m) (hc : c^2 = (m:K)) (hy : y^2 = ev z F)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hM : |(m:ℝ)| = 2^(2*C))
    {u : Fin d → ℂ} (hu : ∀ i, ‖u i‖ ≤ 2^ρ) (he : Factors F m u) :
    height z * gap z ^ 2 ≤ d * (3*(1+C)+ρ) :=
  factor_gap hz hd hf ho hm hc hy hC hρ hM hu he
    (fun _ => energy_input (branch_of_factors (by positivity) hu he) hM hf
      (weighted_of_factors hu he hM) hm _)

theorem degree_one (hz : z ≠ 0) (hd : F.natDegree = 1)
    (hm : F.coeff 0 = m) (hc : c^2 = (m:K)) (hy : y^2 = ev z F)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hM : |(m:ℝ)| = 2^(2*C))
    (hb : weightedSize F 1 (2^ρ) ≤ 2^(2*C+(1:ℝ)+1*ρ)) :
    height z * gap z ^ 2 ≤ 3*(1+C)+ρ := by
  have hn : m ≠ 0 := Int.cast_ne_zero.mp (abs_pos.mp (by rw [hM];positivity : 0 < |(m:ℝ)|))
  have hp : F ≠ 0 := by intro h;rw [h,natDegree_zero] at hd;omega
  have ha : F.coeff 1 ≠ 0 := by rw [←hd,coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp
  have hPoly : F = Polynomial.C m + Polynomial.C (F.coeff 1)*X := by
    conv_lhs => rw [F.as_sum_range_C_mul_X_pow]
    rw [hd,sum_range_succ,sum_range_succ,sum_range_zero,hm]
    simp
  have hy' : y^2 = (m:K)+(F.coeff 1:K)*z := by
    rw [hy]
    conv_lhs => rw [hPoly]
    simp only [ev,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,Int.coe_castRingHom]
  have hl := linear_height hz hn ha hc hy'
  have hb' : box m (F.coeff 1) ≤ 2^(2*C+1+1*ρ) := by
    apply le_trans _ hb
    apply le_trans _ (weighted_dom hd.le (Real.one_le_rpow (by norm_num) hρ))
    unfold box size
    rw [hd,sum_range_succ,sum_range_succ,sum_range_zero,hm,zero_add]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (box_pos hn _) hb'
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  have ht := mul_le_mul_of_nonneg_left (gap_le z) (mul_nonneg (height_nonneg z) (gap_nonneg z))
  linarith only [ht,hlog,hl,hC,hρ]

/-- Full height bound (2), with the reciprocal-root condition stated
pointwise. The branch of the square root is constructed in the proof. -/
theorem square_height
    (hz : z ≠ 0) (hd : 1 ≤ F.natDegree) (ho : HasOddRoot F)
    (hm : F.coeff 0 = m) (hc : c^2 = (m:K)) (hy : y^2 = ev z F)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hM : |(m:ℝ)| = 2^(2*C))
    (hr : ∀ x : ℂ, ev x F = 0 → ‖x⁻¹‖ ≤ 2^ρ) :
    height z * gap z ^ 2 ≤ F.natDegree * (3*(1+C)+ρ) := by
  have hn : m ≠ 0 := Int.cast_ne_zero.mp (abs_pos.mp (by rw [hM];positivity : 0 < |(m:ℝ)|))
  rcases eq_or_lt_of_le hd with h1|h2
  · obtain ⟨u,hu,he⟩ := choose_factors h1.symm hm hn hr
    have hb := weighted_of_factors hu he hM
    rw [Nat.cast_one] at hb
    rw [←h1,Nat.cast_one,one_mul]
    exact degree_one hz h1.symm hm hc hy hC hρ hM hb
  obtain ⟨u,hu,he⟩ := choose_factors rfl hm hn hr
  exact high_degree hz h2 le_rfl ho hm hc hy hC hρ hM hu he

/-- Unit-circle specialization (1), with constant term one. -/
theorem unit_circle_height
    (hz : z ≠ 0) (hd : 1 ≤ F.natDegree) (ho : HasOddRoot F)
    (hm : F.coeff 0 = 1) (hr : ∀ x : ℂ, ev x F = 0 → ‖x‖ = 1)
    (hy : y^2 = ev z F) :
    height z * gap z ^ 2 ≤ 3 * F.natDegree := by
  have h := square_height hz hd ho hm (c := (1:K)) (by norm_num) hy
    (C := 0) (ρ := 0) le_rfl le_rfl (by norm_num)
    (fun x hx => by rw [norm_inv,hr x hx];norm_num)
  linarith only [h]

/-- The same result in its exclusion form. -/
theorem unit_circle_nonsquare
    (hz : z ≠ 0) (hd : 1 ≤ F.natDegree) (ho : HasOddRoot F)
    (hm : F.coeff 0 = 1) (hr : ∀ x : ℂ, ev x F = 0 → ‖x‖ = 1)
    (h : 3 * (F.natDegree:ℝ) < height z * gap z ^ 2) :
    ¬ IsSquare (ev z F) := by
  rintro ⟨y,hy⟩
  exact h.not_ge (unit_circle_height hz hd ho hm hr (y := y) (by rw [sq];exact hy.symm))

end FirstPrimes.HeightGap
end
