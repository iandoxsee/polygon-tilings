import WeightedIdeal

noncomputable section
namespace Granville
open Real NumberField NumberField.InfinitePlace Module
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

/-- The total slack in the weighted box equals the allowed norm budget
    minus log r. Each place, including a complex place, uses at most the
    total slack, which bounds the corresponding conjugate of r / u. -/
private lemma clearEstimates (u : K) (r : ℕ) (g : 𝓞 K)
    (hu : u ≠ 0) (hr : 0 < r) (id : (g:K)*u = (r:K))
    (weight : InfinitePlace K → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (sum : log (r:ℝ) = ∑ v : InfinitePlace K, (v.mult:ℝ) * (weight v + log (v u)))
    (bounds : ∀ v : InfinitePlace K, v u < exp (-weight v + L)) :
    (r:ℝ) ≤ exp ((finrank ℚ K:ℝ) * L) ∧
    ∀ v : InfinitePlace K, v (g:K) ≤ exp (weight v + (finrank ℚ K:ℝ)*L) := by
  classical
  let slack (v : InfinitePlace K) := L - (weight v + log (v u))
  have pos (v : InfinitePlace K) : 0 < v u := v.val.pos hu
  have low (v : InfinitePlace K) : 0 ≤ slack v := by
    unfold slack
    linarith only [(log_lt_iff_lt_exp (pos v)).mpr (bounds v)]
  have good (v : InfinitePlace K) (_ : v ∈ Finset.univ) : 0 ≤ (v.mult:ℝ) * slack v :=
    mul_nonneg (Nat.cast_nonneg _) (low v)
  have total : ∑ v : InfinitePlace K, (v.mult:ℝ) * slack v =
      (finrank ℚ K:ℝ) * L - log (r:ℝ) := by
    rw [sum]
    simp only [slack, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum,
      sum_mult_eq]
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  constructor
  · exact (log_le_iff_le_exp rp).mp (sub_nonneg.mp (total ▸ Finset.sum_nonneg good))
  intro v
  have part : slack v ≤ (finrank ℚ K:ℝ)*L - log (r:ℝ) :=
    (le_mul_of_one_le_left (low v) one_le_mult).trans
      ((Finset.single_le_sum good (Finset.mem_univ v)).trans_eq total)
  have hv : v (g:K) * v u = (r:ℝ) := by rw [← map_mul,id,InfinitePlace.map_natCast]
  have pg : 0 < v (g:K) := pos_of_mul_pos_left (hv.symm ▸ rp) (pos v).le
  have lg := log_mul pg.ne' (pos v).ne'
  rw [hv] at lg
  apply (log_le_iff_le_exp pg).mp
  unfold slack at part
  linarith only [part,lg,hL]

/-- Clear a grouped ideal at prescribed archimedean weights. The
    reciprocal multiplier u works on *all* elements of I. -/
theorem clearIdeal (I : Ideal (𝓞 K)) (nz : I ≠ ⊥) (weight : InfinitePlace K → ℝ)
    (sum : ∑ v, (v.mult:ℝ)*weight v = Real.log (Ideal.absNorm I))
    {F:ℝ} (hf : 1 ≤ F) (disc : rootDiscr K ≤ Real.exp (4*F)) :
    ∃ (u : K) (r : ℕ) (g : 𝓞 K), u ≠ 0 ∧ 0 < r ∧ g ∈ I ∧ (g:K)*u = (r:K) ∧
      (∀ x : 𝓞 K, x ∈ I → IsIntegral ℤ ((x:K)*u)) ∧
      (r:ℝ) ≤ Real.exp (5 * (Module.finrank ℚ K:ℝ)*F) ∧
      ∀ v : InfinitePlace K, v u ≤ Real.exp (-weight v+5*F) ∧
        v (g:K) ≤ Real.exp (weight v+5*(Module.finrank ℚ K:ℝ)*F) := by
  classical
  have n : (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    mt FractionalIdeal.coeIdeal_eq_zero.mp nz
  have pos : (0:ℝ) < Ideal.absNorm I :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp nz))
  let inv := (Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K) n)⁻¹
  have iv : inv.val = (I : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := Units.val_inv_eq_inv_val _
  have norm : exp (∑ v, (v.mult:ℝ)*(-weight v)) =
      (FractionalIdeal.absNorm inv.val : ℝ) := by
    simp only [mul_neg, Finset.sum_neg_distrib, exp_neg, sum, exp_log pos, iv, map_inv₀,
      FractionalIdeal.coeIdeal_absNorm, Rat.cast_inv, Rat.cast_natCast]
  obtain ⟨u,hi,hu,hb⟩ := boxAtWeights inv (fun v => -weight v) norm hf disc
  rw [iv, FractionalIdeal.mem_inv_iff n] at hi
  obtain ⟨J,hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp
    (FractionalIdeal.spanSingleton_mul_le_iff.mpr hi)
  let r := Ideal.absNorm J
  have rp : 0 < r := by
    apply Nat.pos_of_ne_zero
    intro bad
    have z : (J : FractionalIdeal (𝓞 K)⁰ K) = 0 :=
      FractionalIdeal.coeIdeal_eq_zero.mpr (Ideal.absNorm_eq_zero_iff.mp bad)
    rw [hJ] at z
    exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hu) n z
  obtain ⟨x,hx,he⟩ := (FractionalIdeal.eq_spanSingleton_mul.mp hJ).1 _
    (FractionalIdeal.mem_coeIdeal_of_mem _ (Ideal.absNorm_mem J))
  obtain ⟨g,hg,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
  have eg : (g:K)*u = (r:K) := by
    rw [mul_comm]
    rw [map_natCast] at he
    exact he
  have all (x : 𝓞 K) (hx : x ∈ I) : IsIntegral ℤ ((x:K)*u) := by
    obtain ⟨z,hz⟩ := (FractionalIdeal.mem_one_iff _).mp
      (hi _ (FractionalIdeal.mem_coeIdeal_of_mem _ hx))
    rw [mul_comm]
    change IsIntegral ℤ (u * algebraMap (𝓞 K) K x)
    rw [← hz]
    exact z.property
  have cost : log (r:ℝ) = ∑ v : InfinitePlace K, (v.mult:ℝ) * (weight v + log (v u)) := by
    have hn := congrArg FractionalIdeal.absNorm hJ
    rw [map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
      FractionalIdeal.coeIdeal_absNorm, mul_comm] at hn
    have pu (v : InfinitePlace K) : 0 < v u := v.val.pos hu
    apply exp_injective
    simp only [mul_add, Finset.sum_add_distrib, sum, exp_add, exp_log pos, exp_sum, exp_nat_mul,
      exp_log (Nat.cast_pos.mpr rp : (0:ℝ) < r), exp_log (pu _) ]
    rw [prod_eq_abs_norm]
    exact_mod_cast hn
  obtain ⟨rle,gle⟩ := clearEstimates u r g hu rp eg weight (by linarith only [hf] : 0 ≤ 5*F) cost hb
  refine ⟨u,r,g,hu,rp,hg,eg,all,?_,fun v => ⟨(hb v).le,?_⟩⟩
  · rw [mul_comm 5, mul_assoc]
    exact rle
  · rw [mul_comm 5, mul_assoc]
    exact gle v

#print axioms clearIdeal
end Granville

