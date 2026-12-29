import GapAnalytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Building the branch by multiplying the principal square roots. -/
noncomputable section
open NumberField Metric Polynomial Finset
open scoped Classical
namespace FirstPrimes.HeightGap

def rootFactor (u x : ℂ) := (1-u*x)^(1/2:ℂ)

theorem rootFactor_sq (u x : ℂ) : rootFactor u x ^ 2 = 1-u*x := by
  unfold rootFactor
  rw [←Complex.cpow_mul_nat]
  norm_num

theorem rootFactor_regular {R : ℝ} (hr : 0 < R) {u : ℂ} (hu : ‖u‖ ≤ R) :
    DiffContOnCl ℂ (rootFactor u) (ball 0 R⁻¹) := by
  have hd : Differentiable ℂ (fun x : ℂ => 1-u*x) :=
    (differentiable_const _).sub ((differentiable_const _).mul differentiable_id)
  constructor
  · intro x hx
    have h : ‖x‖ < R⁻¹ := by simpa [mem_ball] using hx
    have ht : (u*x).re < 1 := by
      apply (Complex.re_le_norm _).trans_lt
      rw [norm_mul]
      exact ((mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left h hr)).trans_eq (mul_inv_cancel₀ hr.ne')
    have hs : 1-u*x ∈ Complex.slitPlane := Or.inl (by rw [Complex.sub_re,Complex.one_re];exact sub_pos.mpr ht)
    exact ((hd x).cpow_const hs).differentiableWithinAt
  intro x hx
  have h : ‖x‖ ≤ R⁻¹ := by simpa [mem_closedBall] using closure_ball_subset_closedBall hx
  have ht : (u*x).re ≤ 1 := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul]
    exact (mul_le_mul hu h (norm_nonneg _) hr.le).trans_eq (mul_inv_cancel₀ hr.ne')
  have hs : 0 ≤ (1-u*x).re := by rw [Complex.sub_re,Complex.one_re];exact sub_nonneg.mpr ht
  have hpow : ContinuousAt (fun y : ℂ => y^(1/2:ℂ)) (1-u*x) :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl hs) (by norm_num)
  exact (hpow.comp (f := fun x : ℂ => 1-u*x) (hd x).continuousAt).continuousWithinAt

variable {d : ℕ} {C ρ R : ℝ} {F : ℤ[X]} {m : ℤ} {u : Fin d → ℂ}

def Factors (F : ℤ[X]) (m : ℤ) (u : Fin d → ℂ) : Prop :=
  F.map (Int.castRingHom ℂ) = Polynomial.C (m:ℂ) * ∏ i, (1-Polynomial.C (u i)*X)

theorem branch_of_factors (hr : 0 < R) (hu : ∀ i, ‖u i‖ ≤ R) (he : Factors F m u) :
    Branch F m R⁻¹ (fun x => ∏ i, rootFactor (u i) x) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact DifferentiableOn.fun_finset_prod fun i _ => (rootFactor_regular hr (hu i)).1
  · exact continuousOn_finset_prod _ fun i _ => (rootFactor_regular hr (hu i)).2
  · simp [rootFactor]
  intro x _
  unfold ev
  rw [eval₂_eq_eval_map,he,eval_mul,eval_C,eval_prod,←prod_pow]
  simp [rootFactor_sq]


def truncated (P : ℂ[X]) (d : ℕ) (R : ℝ) :=
  ∑ i ∈ range (d+1), ‖P.coeff i‖ * R^(d-i)

theorem shift_truncated {v : ℂ} (P : ℂ[X]) (d : ℕ) (hr : 0 < R) (hv : ‖v‖ ≤ R) :
    truncated (Polynomial.C v * P * X) d R ≤ truncated P d R := by
  unfold truncated
  rw [sum_range_succ',sum_range_succ]
  simp only [coeff_mul_X_zero,norm_zero,zero_mul,add_zero]
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply sum_le_sum
  intro i hi
  rw [coeff_mul_X,coeff_C_mul,norm_mul]
  have hi' : i < d := mem_range.mp hi
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _)) (pow_pos hr _).le).trans_eq
  rw [show d-i=d-(i+1)+1 by omega,pow_succ]
  ring

theorem step_truncated {v : ℂ} (P : ℂ[X]) (d : ℕ) (hr : 0 < R) (hv : ‖v‖ ≤ R) :
    truncated (P*(1-Polynomial.C v*X)) d R ≤ truncated P d R * 2 := by
  rw [mul_sub,mul_one,←mul_assoc,mul_comm P (Polynomial.C v),mul_two]
  apply le_trans _ (add_le_add le_rfl (shift_truncated P d hr hv))
  unfold truncated
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [coeff_sub,←add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_pos hr _).le

theorem product_truncated (m : ℤ) (hr : 0 < R) (hu : ∀ i, ‖u i‖ ≤ R) (S : Finset (Fin d)) :
    truncated (Polynomial.C (m:ℂ) * ∏ i ∈ S, (1-Polynomial.C (u i)*X)) d R ≤
      |(m:ℝ)| * R^d * 2^S.card := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty,mul_one,card_empty,pow_zero,truncated]
    rw [sum_range_succ']
    simp only [coeff_C]
    simp [Complex.norm_intCast]
  | @insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ]
    rw [mul_comm (1-Polynomial.C (u i)*X),←mul_assoc,←mul_assoc]
    exact (step_truncated _ d hr (hu i)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem weighted_of_factors (hu : ∀ i, ‖u i‖ ≤ 2^ρ) (he : Factors F m u)
    (hm : |(m:ℝ)| = 2^(2*C)) :
    weightedSize F d (2^ρ) ≤ 2^(2*C+d+d*ρ) := by
  have ht := product_truncated m (by positivity : 0 < (2:ℝ)^ρ) hu univ
  rw [← he,card_univ,Fintype.card_fin,hm] at ht
  simp only [truncated,coeff_map,Int.coe_castRingHom,Complex.norm_intCast] at ht
  apply ht.trans_eq
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
    ← Real.rpow_natCast (2:ℝ) d,←Real.rpow_add (by norm_num : (0:ℝ)<2),
    ←Real.rpow_add (by norm_num : (0:ℝ)<2)]
  congr 1
  ring

variable {K : Type*} [Field K] [NumberField K] {c y z : K}

theorem factor_gap
    (hz : z ≠ 0) (hd : 2 ≤ d) (hf : F.natDegree ≤ d) (ho : HasOddRoot F)
    (hm : F.coeff 0 = m) (hc : c^2 = (m:K)) (hy : y^2 = ev z F)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hM : |(m:ℝ)| = 2^(2*C)) (hu : ∀ i, ‖u i‖ ≤ 2^ρ) (he : Factors F m u)
    (energy : 0 < gap z → EnergyInput F m d (radius d (gap z)) C ρ) :
    height z * gap z ^ 2 ≤ d * (3*(1+C)+ρ) :=
  analytic_gap hz hd hf ho hm hc hy hC hρ hM (weighted_of_factors hu he hM)
    energy (branch_of_factors (by positivity) hu he)

end FirstPrimes.HeightGap
end
