import GapReduction
import Mathlib.Analysis.Complex.AbsMax

/-! The Schwarz estimate from a local factorization at zero. -/
noncomputable section
open Metric Filter Set Polynomial
open scoped Classical Topology
namespace FirstPrimes.HeightGap

theorem order_schwarz {g h : ℂ → ℂ} {s : ℕ} {a M : ℝ}
    (ha : 0 < a) (hg : DiffContOnCl ℂ g (ball 0 a)) (hh : DifferentiableAt ℂ h 0)
    (he : ∀ᶠ w in 𝓝 (0:ℂ), g w = w^s*h w)
    (hbd : ∀ w : ℂ, ‖w‖ = a → ‖g w‖ ≤ M) {z : ℂ}
    (hz : ‖z‖ < a) (hne : z ≠ 0) :
    ‖g z‖ ≤ M / a^s * ‖z‖^s := by
  let H : ℂ → ℂ := fun w => if w = 0 then h 0 else g w / w^s
  have h₀ : DifferentiableAt ℂ H 0 := by
    apply hh.congr_of_eventuallyEq
    filter_upwards [he] with w hw
    by_cases hw' : w = 0
    · simp [H,hw']
    simp only [H,if_neg hw',hw]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ hw')
  have h₁ (x : ℂ) (hx : x ≠ 0) : H =ᶠ[𝓝 x] fun w => g w / w^s := by
    filter_upwards [continuousAt_id.eventually_ne hx] with w hw
    exact if_neg hw
  have hd : DiffContOnCl ℂ H (ball 0 a) := by
    constructor
    · intro x hx
      by_cases he' : x = 0
      · subst x;exact h₀.differentiableWithinAt
      have hgd := hg.1.differentiableAt (isOpen_ball.mem_nhds hx)
      exact ((hgd.div (differentiableAt_id.pow s) (pow_ne_zero _ he')).congr_of_eventuallyEq
        (h₁ x he')).differentiableWithinAt
    intro x hx
    by_cases he' : x = 0
    · subst x;exact h₀.continuousAt.continuousWithinAt
    exact ((hg.2 x hx).div (continuousWithinAt_id.pow s) (pow_ne_zero _ he')).congr_of_eventuallyEq
      ((h₁ x he').filter_mono nhdsWithin_le_nhds) (h₁ x he').eq_of_nhds
  have hb : ∀ w ∈ frontier (ball (0:ℂ) a), ‖H w‖ ≤ M / a^s := by
    intro w hw
    have he' := mem_sphere.mp (frontier_ball_subset_sphere hw)
    rw [dist_zero_right] at he'
    have hn : w ≠ 0 := norm_pos_iff.mp (he' ▸ ha)
    rw [(h₁ w hn).eq_of_nhds,norm_div,norm_pow,he']
    exact div_le_div_of_nonneg_right (hbd w he') (pow_pos ha s).le
  have hz' : z ∈ ball (0:ℂ) a := by simpa [mem_ball] using hz
  have hx := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hb
    (subset_closure hz')
  rw [(h₁ z hne).eq_of_nhds, norm_div, norm_pow] at hx
  exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hne) _)).mp hx

theorem diff_eval (P : ℤ[X]) : Differentiable ℂ (fun z : ℂ => ev z P) := by
  simp only [ev,eval₂_eq_eval_map]
  exact Polynomial.differentiable _

theorem ev_radical_error {F : ℤ[X]} {m : ℤ} (hm : F.coeff 0 = m) (hn : m ≠ 0)
    (s : ℕ) :
    ∃ J : ℤ[X], ∀ t u : ℂ, (m:ℂ)*u^2 = ev (4*(m:ℂ)*t) F →
      (ev t (radical F m s))^2 - u^2 = 4*t^s*ev t J := by
  obtain ⟨J,hJ⟩ := radical_error hm s
  refine ⟨J,?_⟩
  intro t u hu
  rw [←ev_rescale] at hu
  have he := congrArg (ev t) hJ
  simp only [ev,eval₂_sub,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,eval₂_ofNat,Int.coe_castRingHom] at he
  apply mul_left_cancel₀ (show (m:ℂ) ≠ 0 from Int.cast_ne_zero.mpr hn)
  rw [mul_sub,hu]
  unfold ev
  linear_combination he


structure Branch (F : ℤ[X]) (m : ℤ) (a : ℝ) (f : ℂ → ℂ) : Prop where
  regular : DiffContOnCl ℂ f (ball 0 a)
  one : f 0 = 1
  square : ∀ x : ℂ, ‖x‖ ≤ a → (m:ℂ)*(f x)^2 = ev x F

variable {F A B : ℤ[X]} {m : ℤ} {r s : ℕ} {f : ℂ → ℂ} {a : ℝ}

theorem local_factor (p : Approx F A B m r s) (hm : F.coeff 0 = m) (hn : m ≠ 0)
    (ha : 0 < a) (h : Branch F m a f) :
    ∃ H : ℂ → ℂ, DifferentiableAt ℂ H 0 ∧
      ∀ᶠ x in 𝓝 (0:ℂ), ev x A - f x * ev x B = x^s * H x := by
  obtain ⟨J,hJ⟩ := ev_radical_error hm hn s
  let q : ℂ := 4*(m:ℂ)
  have hq : q ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hn)
  let t := fun x : ℂ => x/q
  have ht : Differentiable ℂ t := differentiable_id.div_const q
  let G := fun x => ev (t x) (radical F m s)
  have hg : G 0 = 1 := by simp [G,t,radical,ev]
  have hg' : Differentiable ℂ G := (diff_eval _).comp ht
  have hzero : (0:ℂ) ∈ ball 0 a := mem_ball_self ha
  have hf := h.regular.1.differentiableAt (isOpen_ball.mem_nhds hzero)
  have hne : G 0 + f 0 ≠ 0 := by rw [hg,h.one]; norm_num
  let H : ℂ → ℂ := fun x =>
    (q^r * ev (t x) p.D + (4*ev (t x) J * ev x B)/(G x+f x))/q^s
  refine ⟨H,?_,?_⟩
  · have hd : DifferentiableAt ℂ (fun x => q^r * ev (t x) p.D) 0 :=
      (differentiableAt_const _).mul (((diff_eval _).comp ht) 0)
    have hj : DifferentiableAt ℂ (fun x => 4*ev (t x) J * ev x B) 0 :=
      ((differentiableAt_const _).mul (((diff_eval _).comp ht) 0)).mul (diff_eval _ 0)
    exact (hd.add (hj.div ((hg' 0).add hf) hne)).div_const _
  have hev : ∀ᶠ x in 𝓝 (0:ℂ), G x + f x ≠ 0 := ((hg' 0).add hf).continuousAt.eventually_ne hne
  filter_upwards [hev,isOpen_ball.eventually_mem hzero] with x hx hxa
  have hxt : 4*(m:ℂ)*t x = x := mul_div_cancel₀ _ hq
  have hj := hJ (t x) (f x) (by rw [hxt];exact h.square x (by simpa [mem_ball] using (show dist x 0 ≤ a from (mem_ball.mp hxa).le)))
  change G x ^ 2 - f x ^ 2 = _ at hj
  have hdiff : G x - f x = 4*(t x)^s * ev (t x) J / (G x+f x) := by
    rw [eq_div_iff hx,mul_comm,←sq_sub_sq,hj]
  obtain ⟨hU,hV,hD⟩ := ev_approx p (t x)
  rw [hxt] at hU hV
  have hA : ev x A - G x * ev x B = q^r * ((t x)^s*ev (t x) p.D) := by
    rw [hU,hV,←hD]
    unfold q G
    ring
  rw [show ev x A - f x * ev x B =
      (ev x A - G x * ev x B) + (G x-f x)*ev x B by ring,hA,hdiff]
  unfold H
  rw [show t x = x/q from rfl,div_pow]
  ring

theorem schwarz_approx (p : Approx F A B m r s) (hm : F.coeff 0 = m) (hn : m ≠ 0)
    (ha : 0 < a) (h : Branch F m a f) {M : ℝ}
    (hbd : ∀ x : ℂ, ‖x‖ = a → ‖ev x A - f x * ev x B‖ ≤ M) {z : ℂ}
    (hz : ‖z‖ < a) (hne : z ≠ 0) :
    ‖ev z A - f z * ev z B‖ ≤ M / a^s * ‖z‖^s := by
  obtain ⟨H,hH,hg⟩ := local_factor p hm hn ha h
  have hreg : DiffContOnCl ℂ (fun x => ev x A - f x * ev x B) (ball 0 a) :=
    ⟨(diff_eval A).differentiableOn.sub (h.regular.1.mul (diff_eval B).differentiableOn),
     (diff_eval A).continuous.continuousOn.sub (h.regular.2.mul (diff_eval B).continuous.continuousOn)⟩
  exact order_schwarz ha hreg hH hg hbd hz hne

end FirstPrimes.HeightGap
end
