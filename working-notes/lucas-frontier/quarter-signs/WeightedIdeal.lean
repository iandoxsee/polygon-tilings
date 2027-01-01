import PriceBounds
import OAI.NumberTheory.Transcendence.Arith.Scl
open OAI.NumberTheory.Lucas

noncomputable section
namespace Granville
open Real NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Module LucasContact BoxSplit
open scoped NNReal ENNReal nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {P Q : ℤ} {m : ℕ}

/-- A prescribed archimedean box for a fractional ideal. In particular
    the ideal can be the inverse of a nonzero grouped ideal and the desired
    log radii can be negative at individual embeddings. -/
theorem boxAtWeights (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (weight : InfinitePlace K → ℝ)
    (sum : exp (∑ v, v.mult * weight v) = (FractionalIdeal.absNorm I.val : ℝ))
    {F : ℝ} (hF : 1 ≤ F) (disc : rootDiscr K ≤ exp (4*F)) :
    ∃ u ∈ I.val, u ≠ 0 ∧ ∀ v : InfinitePlace K, v u < exp (weight v + 5*F) := by
  classical
  let d := Module.finrank ℚ K
  have pos : 0 < d := Module.finrank_pos
  let f (v : InfinitePlace K) : ℝ≥0 := ⟨exp (weight v + 5*F), (exp_pos _).le⟩
  have volume : ((∏ v, f v ^ v.mult : ℝ≥0) : ℝ) =
      (FractionalIdeal.absNorm I.val:ℝ) * exp (5*F)^d := by
    have e : ∑ v, (v.mult:ℝ) * (weight v + 5*F) = (∑ v, v.mult * weight v) + d*(5*F) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum, sum_mult_eq, d]
    rw [← sum, ← exp_nat_mul, ← exp_add, ← e, exp_sum]
    rw [NNReal.coe_prod]
    apply Finset.prod_congr rfl
    intro v _
    rw [exp_nat_mul]
    exact NNReal.coe_pow _ _
  have norm : 0 < (FractionalIdeal.absNorm I.val:ℝ) := sum ▸ exp_pos _
  have bound : √|(discr K:ℝ)| ≤ exp (4*F)^d := by
    have disc' : |(discr K:ℝ)| ≤ exp (4*F)^d := by
      rw [rootDiscr_def] at disc
      have h := pow_le_pow_left₀ (by positivity) disc d
      rw [rpow_inv_natCast_pow (by positivity) pos.ne'] at h
      simpa only [Int.cast_abs] using h
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,disc'.trans (le_self_pow₀ (one_le_pow₀
      (one_le_exp_iff.mpr (by linarith only [hF]))) (by decide))⟩
  have big : 2 * exp (4*F) < exp (5*F) := by
    have h : 2 < exp F := by
      linarith only [Real.exp_one_gt_d9,exp_le_exp.mpr hF]
    rw [show 5*F = F + 4*F by ring, exp_add]
    exact mul_lt_mul_of_pos_right h (exp_pos _)
  apply exists_ne_zero_mem_ideal_lt K (f := f) I
  rw [convexBodyLT_volume]
  refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left'
    (show 1 ≤ (convexBodyLTFactor K:ℝ≥0∞) by exact_mod_cast one_le_convexBodyLTFactor K))
  apply (ENNReal.toReal_lt_toReal (minkowskiBound_lt_top K I).ne ENNReal.coe_ne_top).mp
  rw [ENNReal.coe_toReal,volume, minkowskiBound,
    volume_fundamentalDomain_fractionalIdealLatticeBasis,volume_fundamentalDomain_latticeBasis,
    mixedEmbedding.finrank,ENNReal.toReal_mul,ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal norm.le, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm,Int.norm_eq_abs]
  have b := mul_le_mul (pow_le_one₀ (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
    (n := nrComplexPlaces K)) bound (sqrt_nonneg _) zero_le_one
  rw [one_mul] at b
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left b norm.le) (by positivity)) ?_
  rw [mul_assoc, mul_comm (exp (4*F)^d), ← mul_pow]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ big (by positivity) pos.ne') norm

#print axioms boxAtWeights

/-- Uniform in the Lucas coefficients. The same F works at every grouped
    ideal, and the cost of clearing all three blocks fits the target budget. -/
theorem lucasBoxes (a : FieldData P Q m K) (hp : Admissible P Q) (hm : 0 < m)
    (span : ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:K) a.z m)))
    (p : Setup) (hr : room p.k (Module.finrank ℚ K) (ht a.g) p.H) :
    let d : ℝ := Module.finrank ℚ K
    let F := 1 + ht a.g + log d
    100 * (p.par.E:ℝ)^2 * d * F ≤ p.H/(sep p.toParams)^67 ∧
    ∀ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (weight : InfinitePlace K → ℝ),
      exp (∑ v, v.mult * weight v) = (FractionalIdeal.absNorm I.val : ℝ) →
      ∃ u ∈ I.val, u ≠ 0 ∧ ∀ v : InfinitePlace K, v u < exp (weight v + 5*F) := by
  intro d F
  have hd : 1 ≤ d := by unfold d; exact_mod_cast Module.finrank_pos
  have hf : 1 ≤ F := by unfold F; linarith only [a.hsmall,log_nonneg hd]
  refine ⟨?_,fun I weight sum => boxAtWeights I weight sum hf (discr_tight a hp hm span)⟩
  have joint := (a.fields hr).2
  have pn : 1 ≤ (FieldData.need K p:ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos _)
  have e : (p.par.E:ℝ) ≤ p.s := by exact_mod_cast p.par.E_le
  have ht : 100 * (p.par.E:ℝ)^2 * d ≤ (p.s:ℝ)^9 * (2*d)^8 := by
    scl only [p.s_lo,hd,e]
  have sp : 1 ≤ sep p.toParams := one_le_exp_iff.mpr (by positivity)
  have cmp : 100 * (p.par.E:ℝ)^2 * d * F ≤ a.overhead p.s :=
    mul_le_mul_of_nonneg_right ht (zero_le_one.trans hf)
  exact cmp.trans ((le_mul_of_one_le_left ((by positivity :
    0 ≤ 100 * (p.par.E:ℝ)^2 * d * F).trans cmp) pn).trans
    (joint.trans (div_le_div_of_nonneg_left p.H_pos.le (by positivity)
      (pow_le_pow_right₀ sp (by decide : 67 ≤ 70)))))

#print axioms lucasBoxes
end Granville
