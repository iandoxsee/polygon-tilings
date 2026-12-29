import GapSchwarz

/-! Using a holomorphic branch of the square root on the convergence disk. -/
noncomputable section
open NumberField Polynomial
open scoped Classical
namespace FirstPrimes.HeightGap

variable {d r : ℕ} {C ρ : ℝ} {F A B : ℤ[X]} {m : ℤ} {f : ℂ → ℂ}

theorem on_circle {P : ℤ[X]} {x : ℂ} {R : ℝ} (hp : P.natDegree ≤ r)
    (hr : 0 < R) (hx : ‖x‖ = R⁻¹) :
    ‖ev x P‖ ≤ weightedSize P r R * (R⁻¹)^r := by
  exact evaluate_weighted (InfinitePlace.mk (RingHom.id ℂ)) hp (mul_inv_cancel₀ hr.ne').ge
    (z := x) hx.le

theorem branch_boundary (hf : Branch F m ((2:ℝ)^ρ)⁻¹ f)
    (hm : |(m:ℝ)| = 2^(2*C)) (hd : F.natDegree ≤ d)
    (hF : weightedSize F d (2^ρ) ≤ 2^(2*C+d+d*ρ))
    {x : ℂ} (hx : ‖x‖ = ((2:ℝ)^ρ)⁻¹) : ‖f x‖ ≤ 2^((d:ℝ)/2) := by
  have hR : 0 < (2:ℝ)^ρ := by positivity
  have h := (on_circle hd hR hx).trans
    (mul_le_mul_of_nonneg_right hF (by positivity))
  rw [←hf.square x hx.le,norm_mul,norm_pow,Complex.norm_intCast,hm] at h
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(2*C))
  apply h.trans_eq
  rw [inv_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
    ←Real.rpow_neg (by norm_num : (0:ℝ)≤2),
    ←Real.rpow_add (by norm_num : (0:ℝ)<2),sq,
    ←Real.rpow_add (by norm_num : (0:ℝ)<2),←Real.rpow_add (by norm_num : (0:ℝ)<2)]
  congr 1
  ring

theorem rem_boundary (hb : Built F A B m d r C ρ) (hf : Branch F m ((2:ℝ)^ρ)⁻¹ f)
    (hm : |(m:ℝ)| = 2^(2*C)) (hd : F.natDegree ≤ d)
    (hF : weightedSize F d (2^ρ) ≤ 2^(2*C+d+d*ρ))
    {x : ℂ} (hx : ‖x‖ = ((2:ℝ)^ρ)⁻¹) :
    ‖ev x A - f x * ev x B‖ ≤
      2*2^(Mbits d r C ρ + bits r)*2^((d:ℝ)/2)*(((2:ℝ)^ρ)⁻¹)^r := by
  have hR : 0 < (2:ℝ)^ρ := by positivity
  have ha := (on_circle hb.degA hR hx).trans
    (mul_le_mul_of_nonneg_right hb.wa (by positivity))
  have hv := (on_circle hb.degB hR hx).trans
    (mul_le_mul_of_nonneg_right hb.wb (by positivity))
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  apply (add_le_add ha (mul_le_mul (branch_boundary hf hm hd hF hx) hv
    (norm_nonneg _) (by positivity))).trans_eq
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2) (Mbits d r C ρ + bits r)]
  ring

variable {K : Type*} [Field K] {c y z : K}

theorem map_ev (φ : K →+* ℂ) (z : K) (P : ℤ[X]) : φ (ev z P) = ev (φ z) P := by
  unfold ev
  rw [hom_eval₂,RingHom.ext_int (φ.comp _) (Int.castRingHom ℂ)]

theorem matched_branch (v : InfinitePlace K) (hc : c^2 = (m:K)) (hy : y^2 = ev z F)
    (hf : Branch F m ((2:ℝ)^ρ)⁻¹ f) (hx : ‖v.embedding z‖ ≤ ((2:ℝ)^ρ)⁻¹) (A B : ℤ[X]) :
    ∃ b, v (candidate c y z A B b) =
      v c * ‖ev (v.embedding z) A - f (v.embedding z)*ev (v.embedding z) B‖ := by
  have he : (v.embedding c * f (v.embedding z))^2 = (v.embedding y)^2 := by
    rw [mul_pow,←map_pow,hc,map_intCast,hf.square _ hx,←map_pow,hy,map_ev]
  have hs : ∃ b : Bool, v.embedding (if b then y else -y) =
      v.embedding c * f (v.embedding z) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
    · exact ⟨true,e.symm⟩
    exact ⟨false,by simpa using e.symm⟩
  obtain ⟨b,hb⟩ := hs
  refine ⟨b,?_⟩
  change v (c*ev z A - (if b then y else -y)*ev z B) = _
  rw [← InfinitePlace.norm_embedding_eq,← InfinitePlace.norm_embedding_eq,
    map_sub,map_mul,map_mul,hb,map_ev,map_ev,←norm_mul]
  congr 1
  ring

theorem inner_by_branch (hz : z ≠ 0) (hc : c^2 = (m:K)) (hy : y^2 = ev z F)
    (hb : Built F A B m d r C ρ) (hf : Branch F m ((2:ℝ)^ρ)⁻¹ f)
    (hm : |(m:ℝ)| = 2^(2*C)) (hd : F.natDegree ≤ d)
    (hF : weightedSize F d (2^ρ) ≤ 2^(2*C+d+d*ρ)) (h0 : F.coeff 0 = m) :
    Inner z y c A B d r C ρ := by
  intro v hv
  have hR : 0 < (2:ℝ)^ρ := by positivity
  have hx : ‖v.embedding z‖ < ((2:ℝ)^ρ)⁻¹ := by
    rw [InfinitePlace.norm_embedding_eq,inv_eq_one_div,lt_div_iff₀ hR,mul_comm]
    exact hv
  have hn : m ≠ 0 := Int.cast_ne_zero.mp (abs_pos.mp (by rw [hm];positivity : 0 < |(m:ℝ)|))
  have hc' : v c ≤ 2^C := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [←map_pow,hc,inf_int,hm,sq,←Real.rpow_add (by norm_num : (0:ℝ)<2),two_mul]
  obtain ⟨b,hb'⟩ := matched_branch v hc hy hf hx.le A B
  obtain ⟨p⟩ := hb.order
  have h := schwarz_approx p h0 hn (inv_pos.mpr hR) hf
    (fun _ hw => rem_boundary hb hf hm hd hF hw) hx ((_root_.map_ne_zero v.embedding).mpr hz)
  refine ⟨b, ?_⟩
  rw [hb']
  apply (mul_le_mul hc' h (norm_nonneg _) (by positivity)).trans_eq
  rw [InfinitePlace.norm_embedding_eq, pow_add (((2:ℝ)^ρ)⁻¹) r (r-d+1),prefactor]
  rw [inv_pow,inv_pow]
  field_simp


variable [NumberField K]

theorem analytic_gap
    (hz : z ≠ 0) (hd : 2 ≤ d) (hf : F.natDegree ≤ d) (ho : HasOddRoot F)
    (hm : F.coeff 0 = m) (hc : c^2 = (m:K)) (hy : y^2 = ev z F)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hM : |(m:ℝ)| = 2^(2*C)) (hF : weightedSize F d (2^ρ) ≤ 2^(2*C+d+d*ρ))
    (energy : 0 < gap z → EnergyInput F m d (radius d (gap z)) C ρ)
    (branch : Branch F m ((2:ℝ)^ρ)⁻¹ f) :
    height z * gap z ^ 2 ≤ d * (3*(1+C)+ρ) :=
  reduced_gap hz hd hf ho hm hc hy hC hρ hM hF energy
    (fun _ _ _ hb => inner_by_branch hz hc hy hb branch hM hf hF hm)

end FirstPrimes.HeightGap
end
