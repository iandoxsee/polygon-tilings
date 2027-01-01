import TargetFactors
import WeightedIdeal

noncomputable section
namespace Granville
open Real NumberField NumberField.InfinitePlace LucasContact BoxSplit
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.ABC.Rational
variable {K : Type} [Field K] [NumberField K] {E : ℕ}


/-- Put all embedding variation in one exponent while preserving the ideal norms. -/
theorem archProfile (a : 𝓞 K) (an : (a:K) ≠ 0) {H : ℝ}
    (size : ∀ v : InfinitePlace K, log (v (a:K)) ≤ H+1)
    (I : Fin E → Ideal (𝓞 K)) (hI : ∀ j, I j ≠ ⊥)
    (eq : ∏ j, I j ^ powIdx j = Ideal.span {a}) (x : Fin E) :
    ∃ (B : Fin E → ℝ) (L : Fin E → InfinitePlace K → ℝ),
      (∀ j, 0 ≤ B j) ∧ (∀ j, B j ≤ H+1) ∧ (∑ j, (powIdx j:ℝ)*B j) ≤ H+1 ∧
      (∀ j, ∑ v, (v.mult:ℝ)*L j v = log (Ideal.absNorm (I j))) ∧
      (∀ v, ∑ j, (powIdx j:ℝ)*L j v = log (v (a:K))) ∧
      (∀ j v, L j v ≤ B j) ∧
      (∀ v, L x v = B x - (H+1-log (v (a:K)))/powIdx x) := by
  classical
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 < d := by unfold d; exact_mod_cast Module.finrank_pos
  let w (j : Fin E) := log (Ideal.absNorm (I j))/d
  let M := ∑ j, (powIdx j:ℝ)*w j
  have iw (j : Fin E) : 1 ≤ (Ideal.absNorm (I j):ℝ) :=
    Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (hI j)))
  have dw (j : Fin E) : d * w j = log (Ideal.absNorm (I j)) := mul_div_cancel₀ _ hd.ne'
  have mass : ∑ v : InfinitePlace K, (v.mult:ℝ)*log (v (a:K)) = d*M := by
    have prod : ∏ v : InfinitePlace K, v (a:K) ^ v.mult =
        ∏ j, (Ideal.absNorm (I j):ℝ) ^ powIdx j := by
      rw [prod_eq_abs_norm, ← Algebra.coe_norm_int, ← Int.cast_abs, Rat.cast_intCast]
      have q := congrArg (fun J => (Ideal.absNorm J:ℝ)) eq
      simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow, Ideal.absNorm_span_singleton] at q
      simpa using q.symm
    have l := congrArg Real.log prod
    rw [log_prod (fun v _ => pow_ne_zero _ (v.val.pos an).ne'),
      log_prod (fun j _ => pow_ne_zero _ (zero_lt_one.trans_le (iw j)).ne')] at l
    simp only [log_pow] at l
    unfold M
    rw [l, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [mul_left_comm d, dw])
  have bound : M ≤ H+1 := by
    apply le_of_mul_le_mul_left _ hd
    rw [← mass]
    have t := Finset.sum_le_sum (s := Finset.univ)
      (fun v _ => mul_le_mul_of_nonneg_left (size v) (Nat.cast_nonneg v.mult))
    simpa only [← Finset.sum_mul, ← Nat.cast_sum, sum_mult_eq, d] using t
  let A (t : ℝ) (j : Fin E) := w j + if j = x then (t-M)/powIdx x else 0
  have px : 0 < (powIdx x:ℝ) := by exact_mod_cast powIdx_pos x
  have total (t : ℝ) : ∑ j, (powIdx j:ℝ)*A t j = t := by
    simp only [A, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_div_cancel₀ _ px.ne']
    change M + (t-M) = t
    ring
  have pos (j : Fin E) : 0 ≤ A (H+1) j := by
    apply add_nonneg (div_nonneg (log_nonneg (iw j)) hd.le)
    split
    · exact div_nonneg (sub_nonneg.mpr bound) px.le
    · exact le_rfl
  refine ⟨A (H+1), fun j v => A (log (v (a:K))) j, pos, ?_, (total _).le, ?_,
    fun _ => total _, ?_, ?_⟩
  · intro j
    exact (le_mul_of_one_le_left (pos j) (Nat.one_le_cast.mpr (powIdx_pos j))).trans
      ((Finset.single_le_sum (f := fun y => (powIdx y:ℝ)*A (H+1) y)
        (fun y _ => mul_nonneg (Nat.cast_nonneg _) (pos y)) (Finset.mem_univ j)).trans_eq (total _))
  · intro j
    by_cases h : j = x
    · subst j
      simp only [A, ite_true, mul_add, Finset.sum_add_distrib, ← mul_div_assoc, mul_sub,
        ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum,
        sum_mult_eq, mass]
      change d * w x + (d*M - d*M) / (powIdx x:ℝ) = _
      simp [dw]
    · simp only [A, ite_eq_right h, add_zero, ← Finset.sum_mul, ← Nat.cast_sum, sum_mult_eq]
      exact dw j
  · intro j v
    unfold A
    apply add_le_add le_rfl
    split
    · exact div_le_div_of_nonneg_right (sub_le_sub_right (size v) _) px.le
    · exact le_rfl
  · intro v
    simp only [A, ite_true]
    ring

#print axioms archProfile
end Granville
