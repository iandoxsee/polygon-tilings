import GapFactors
import Mathlib.Analysis.Complex.MeanValue

/-! A finite Parseval argument. Removing a constant term gives an exact
orthogonal decomposition by the mean value property on a disk. -/
noncomputable section
open Metric Polynomial Finset Real
open scoped Classical ComplexConjugate
namespace FirstPrimes.HeightGap

variable {a : ℝ} {f g : ℂ → ℂ}

def squareMean (a : ℝ) (g : ℂ → ℂ) := circleAverage (fun x => ‖g x‖^2) 0 a

theorem average_mono {u v : ℂ → ℝ} (hu : CircleIntegrable u 0 a)
    (hv : CircleIntegrable v 0 a) (he : ∀ x ∈ sphere (0:ℂ) |a|, u x ≤ v x) :
    circleAverage u 0 a ≤ circleAverage v 0 a := by
  have hs : CircleIntegrable (u-v) 0 a := by rw [sub_eq_add_neg];exact hu.add hv.neg
  have h := circleAverage_mono_on_of_le_circle hs
    (a := 0) (fun x hx => sub_nonpos.mpr (he x hx))
  rw [circleAverage_sub hu hv] at h
  exact sub_nonpos.mp h

theorem mean_integrable (ha : 0 < a) (hf : DiffContOnCl ℂ f (ball 0 a)) :
    CircleIntegrable (fun x => ‖f x‖^2) 0 a := by
  apply ContinuousOn.circleIntegrable ha.le
  exact ((hf.continuousOn_ball.mono sphere_subset_closedBall).norm).pow 2

theorem mean_nonneg (ha : 0 < a) (hf : DiffContOnCl ℂ f (ball 0 a)) : 0 ≤ squareMean a f := by
  have h₀ : CircleIntegrable (fun _ => (0:ℝ)) 0 a :=
    ContinuousOn.circleIntegrable ha.le continuousOn_const
  have h := average_mono h₀ (mean_integrable ha hf) (fun x _ => sq_nonneg _)
  rw [circleAverage_const] at h
  exact h

theorem mean_congr (ha : 0 < a) (he : ∀ x : ℂ, ‖x‖ = a → f x = g x) :
    squareMean a f = squareMean a g := by
  apply circleAverage_congr_sphere
  intro x hx
  dsimp only
  rw [he x (by simpa [mem_sphere,abs_of_pos ha] using hx)]

theorem mean_dominated {M : ℝ} (ha : 0 < a)
    (hf : DiffContOnCl ℂ f (ball 0 a)) (hg : DiffContOnCl ℂ g (ball 0 a))
    (he : ∀ x : ℂ, ‖x‖ = a → ‖f x‖ ≤ M * ‖g x‖) :
    squareMean a f ≤ M^2 * squareMean a g := by
  have h : CircleIntegrable (M^2 • (fun x => ‖g x‖^2)) 0 a :=
    (mean_integrable ha hg).const_smul
  have h' := average_mono (mean_integrable ha hf) h (by
    intro x hx
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (he x (by simpa [mem_sphere,abs_of_pos ha] using hx)) 2
    rw [mul_pow] at h₁
    exact h₁)
  rw [circleAverage_smul] at h'
  exact h'

theorem disk_mean (ha : 0 < a) (hf : DiffContOnCl ℂ f (ball 0 a)) :
    circleAverage f 0 a = f 0 := by
  apply circleAverage_of_differentiable_on_off_countable Set.countable_empty
  · rw [abs_of_pos ha]
    exact hf.continuousOn_ball
  intro x hx
  rw [abs_of_pos ha] at hx
  exact hf.1.differentiableAt (isOpen_ball.mem_nhds hx.1)

theorem mean_shift (ha : 0 < a) (hf : DiffContOnCl ℂ f (ball 0 a)) (c : ℂ) :
    squareMean a (fun x => x*f x + c) = ‖c‖^2 + a^2*squareMean a f := by
  let b := fun x : ℂ => x*f x * conj c
  have hb : DiffContOnCl ℂ b (ball 0 a) :=
    ⟨(differentiableOn_id.mul hf.1).mul (differentiableOn_const _),
      (continuousOn_id.mul hf.2).mul continuousOn_const⟩
  have hbi := ContinuousOn.circleIntegrable ha.le (hb.continuousOn_ball.mono sphere_subset_closedBall)
  have hb₀ : circleAverage (Complex.reCLM ∘ b) 0 a = 0 := by
    rw [Complex.reCLM.circleAverage_comp_comm hbi,disk_mean ha hb]
    simp [b]
  let u : ℂ → ℝ := a^2 • (fun x => ‖f x‖^2)
  let v : ℂ → ℝ := fun _ => ‖c‖^2
  let w : ℂ → ℝ := (2:ℝ) • (Complex.reCLM ∘ b)
  have hu : CircleIntegrable u 0 a := (mean_integrable ha hf).const_smul
  have hv : CircleIntegrable v 0 a := ContinuousOn.circleIntegrable ha.le continuousOn_const
  have hw : CircleIntegrable w 0 a := by
    apply CircleIntegrable.const_smul
    apply ContinuousOn.circleIntegrable ha.le
    exact Complex.reCLM.continuous.comp_continuousOn
      (hb.continuousOn_ball.mono sphere_subset_closedBall)
  have he : squareMean a (fun x => x*f x+c) = circleAverage (u+v+w) 0 a := by
    apply circleAverage_congr_sphere
    intro x hx
    have hx' : ‖x‖ = a := by simpa [mem_sphere,abs_of_pos ha] using hx
    change ‖x*f x+c‖^2 = a^2*‖f x‖^2 + ‖c‖^2 + 2*(x*f x*conj c).re
    rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,norm_mul,mul_pow,hx']
  rw [he,circleAverage_add (hu.add hv) hw,circleAverage_add hu hv]
  unfold u v w squareMean
  rw [circleAverage_smul,circleAverage_const,circleAverage_smul,hb₀]
  simp [add_comm]

end FirstPrimes.HeightGap
end
