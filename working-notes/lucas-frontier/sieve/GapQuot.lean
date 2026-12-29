import GapBessel

/-! Matching the integral iteration to a square-root branch on a complex disk. -/
noncomputable section
open Metric Filter Set Polynomial
open scoped Classical Topology
namespace FirstPrimes.HeightGap

theorem regular_quotient {g h : ℂ → ℂ} {s : ℕ} {a : ℝ}
    (hg : DiffContOnCl ℂ g (ball 0 a)) (hh : DifferentiableAt ℂ h 0)
    (he : ∀ᶠ w in 𝓝 (0:ℂ), g w = w^s*h w)
    : ∃ H, DiffContOnCl ℂ H (ball 0 a) ∧ ∀ z, z ≠ 0 → g z = z^s * H z := by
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
  refine ⟨H,hd,?_⟩
  intro z hz
  rw [(h₁ z hz).eq_of_nhds]
  exact (mul_div_cancel₀ _ (pow_ne_zero _ hz)).symm

variable {a : ℝ} {F : ℤ[X]} {m : ℤ} {f : ℂ → ℂ}

theorem reg_product {g : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball 0 a))
    (hg : DiffContOnCl ℂ g (ball 0 a)) : DiffContOnCl ℂ (fun x => f x*g x) (ball 0 a) :=
  ⟨hf.1.mul hg.1,hf.2.mul hg.2⟩

theorem root_quotient (hm : F.coeff 0 = m) (hn : m ≠ 0) (s : ℕ) (ha : 0 < a)
    (hf : DiffContOnCl ℂ f (ball 0 a)) (hf₀ : f 0 = 1)
    (hf₂ : ∀ t : ℂ, ‖t‖ < a → (m:ℂ)*(f t)^2 = ev (4*(m:ℂ)*t) F) :
    ∃ H, DiffContOnCl ℂ H (ball 0 a) ∧
      ∀ t : ℂ, t ≠ 0 → f t = ev t (radical F m s) + t^s*H t := by
  obtain ⟨J,hJ⟩ := ev_radical_error hm hn s
  let G : ℂ → ℂ := fun t => ev t (radical F m s)
  let h : ℂ → ℂ := fun t => (-4)*ev t J/(G t + f t)
  have hg : G 0 = 1 := by simp [G,radical,ev]
  have hne : G 0 + f 0 ≠ 0 := by rw [hg,hf₀];norm_num
  have hb : (0:ℂ) ∈ ball 0 a := mem_ball_self ha
  have hden : DifferentiableAt ℂ (fun t => G t + f t) 0 :=
    (diff_eval _ 0).add (hf.1.differentiableAt (isOpen_ball.mem_nhds hb))
  have hh : DifferentiableAt ℂ h 0 :=
    ((differentiableAt_const _).mul (diff_eval J 0)).div hden hne
  have he : ∀ᶠ t in 𝓝 (0:ℂ), f t - G t = t^s*h t := by
    filter_upwards [isOpen_ball.eventually_mem hb,hden.continuousAt.eventually_ne hne]
      with t ht ht'
    have heq : G t ^ 2 - f t ^ 2 = 4*t^s*ev t J :=
      hJ t (f t) (hf₂ t (by simpa [mem_ball] using ht))
    change G t + f t ≠ 0 at ht'
    unfold h
    rw [←mul_div_assoc,eq_div_iff ht']
    linear_combination -heq
  obtain ⟨H,hH,hq⟩ := regular_quotient (hf.sub (reg_eval (radical F m s))) hh he
  refine ⟨H,hH,?_⟩
  intro t ht
  exact (sub_eq_iff_eq_add'.mp (hq t ht))

/-- The finite Parseval estimate at the radius of convergence. -/
theorem prefix_product {D : ℝ} (hm : F.coeff 0 = m) (hn : m ≠ 0) (s : ℕ) (ha : 0 < a)
    (hf : DiffContOnCl ℂ f (ball 0 a)) (hf₀ : f 0 = 1)
    (hf₂ : ∀ t : ℂ, ‖t‖ < a → (m:ℂ)*(f t)^2 = ev (4*(m:ℂ)*t) F)
    (hbound : ∀ t : ℂ, ‖t‖ = a → ‖f t‖ ≤ D)
    {V : ℤ[X]} {r : ℕ} (hV : V.natDegree ≤ r) :
    prefixMean (radical F m s*V) s a ≤ D^2*prefixMean V (r+1) a := by
  obtain ⟨H,hH,hq⟩ := root_quotient hm hn s ha hf hf₀ hf₂
  have ht := bessel ha (reg_product hH (reg_eval V)) s (radical F m s*V)
  apply ht.trans
  let g := fun x => f x * ev x V
  have he : squareMean a (fun x => ev x (radical F m s*V) + x^s * (H x*ev x V)) =
      squareMean a g := by
    apply mean_congr ha
    intro x hx
    have hne := norm_pos_iff.mp (ha.trans_eq hx.symm)
    unfold g
    rw [hq x hne,add_mul,mul_assoc (x^s)]
    simp only [ev,eval₂_mul]
  rw [he]
  have hd := mean_dominated (M := D) ha (reg_product hf (reg_eval V)) (reg_eval V)
    (fun x hx => by rw [norm_mul];exact mul_le_mul_of_nonneg_right (hbound x hx) (norm_nonneg _))
  rw [polynomial_mean (P := V) (n := r+1) ha
    (fun i hi => coeff_eq_zero_of_natDegree_lt (by omega))] at hd
  exact hd

end FirstPrimes.HeightGap
end
