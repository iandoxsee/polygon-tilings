import GapMain

/-! A root of a nonzero integral polynomial has height bounded by
the base-two logarithm of its coefficient one-norm. -/
noncomputable section
open NumberField Finset Polynomial
open scoped Classical
namespace FirstPrimes.HeightGap
variable {K : Type*} [Field K] [NumberField K]

def size (P : ℤ[X]) : ℝ := ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|

theorem lead_le_size (P : ℤ[X]) : |(P.leadingCoeff : ℝ)| ≤ size P := by
  unfold size
  rw [sum_range_succ, coeff_natDegree]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _)

omit [NumberField K] in
theorem root_identity {P : ℤ[X]} {z : K} (he : P.eval₂ (Int.castRingHom K) z = 0) :
    (P.leadingCoeff:K)*z^P.natDegree*z =
      -(∑ i ∈ range P.natDegree, (P.coeff i:K)*z^(i+1)) := by
  rw [eval₂_eq_sum_range, sum_range_succ, coeff_natDegree] at he
  change (∑ i ∈ range P.natDegree, (P.coeff i:K)*z^i) +
    (P.leadingCoeff:K)*z^P.natDegree = 0 at he
  rw [eq_neg_of_add_eq_zero_right he, neg_mul, sum_mul]
  simp only [pow_succ,mul_assoc]

variable {P : ℤ[X]} {z : K}

omit [NumberField K] in
theorem root_norm (v : AbsoluteValue K ℝ) (he : P.eval₂ (Int.castRingHom K) z = 0) :
    v P.leadingCoeff * (v z)^P.natDegree * v z =
      v (∑ i ∈ range P.natDegree, (P.coeff i:K)*z^(i+1)) := by
  rw [← map_pow,← map_mul,← map_mul,root_identity he,v.map_neg]

omit [NumberField K] in
theorem inf_int (v : InfinitePlace K) (n : ℤ) : v (n:K) = |(n:ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast]
  simp

omit [NumberField K] in
theorem inf_root (v : InfinitePlace K) (he : P.eval₂ (Int.castRingHom K) z = 0) :
    v P.leadingCoeff * max (v z) 1 ≤ size P := by
  rcases le_total (v z) 1 with h|h
  · rw [max_eq_right h,mul_one,inf_int]
    exact lead_le_size P
  rw [max_eq_left h]
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le h) P.natDegree)
  rw [mul_right_comm, show v P.leadingCoeff * v z ^ P.natDegree * v z =
    v (∑ i ∈ range P.natDegree, (P.coeff i:K)*z^(i+1)) from root_norm v.1 he]
  apply (show v (∑ i ∈ range P.natDegree, (P.coeff i:K)*z^(i+1)) ≤
      ∑ i ∈ range P.natDegree, v ((P.coeff i:K)*z^(i+1)) from v.1.sum_le _ _).trans
  unfold size
  rw [sum_range_succ,add_mul,sum_mul]
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply sum_le_sum
  intro i hi
  rw [map_mul,map_pow,inf_int]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (mem_range.mp hi)) (abs_nonneg _)

theorem fin_ultra (v : FinitePlace K) : IsNonarchimedean (v.1 : K → ℝ) := by
  intro x y
  change v (x+y) ≤ max (v x) (v y)
  simp only [← FinitePlace.norm_embedding_eq, FinitePlace.norm_def]
  exact RingOfIntegers.HeightOneSpectrum.isNonarchimedean_adicAbv _ x y

theorem fin_int (v : FinitePlace K) (n : ℤ) : v (n:K) ≤ 1 :=
  (fin_ultra v).apply_intCast_le_one_of_isNonarchimedean

theorem fin_sum (v : FinitePlace K) (n : ℕ) (f : ℕ → K)
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ i < n, v (f i) ≤ R) :
    v (∑ i ∈ range n, f i) ≤ R := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [sum_range_succ]
    apply (fin_ultra v _ _).trans
    exact max_le (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem fin_root (v : FinitePlace K) (he : P.eval₂ (Int.castRingHom K) z = 0) :
    v P.leadingCoeff * max (v z) 1 ≤ 1 := by
  rcases le_total (v z) 1 with h|h
  · rw [max_eq_right h,mul_one]
    exact fin_int v _
  rw [max_eq_left h]
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le h) P.natDegree)
  rw [one_mul,mul_right_comm, show v P.leadingCoeff * v z ^ P.natDegree * v z =
    v (∑ i ∈ range P.natDegree, (P.coeff i:K)*z^(i+1)) from root_norm v.1 he]
  apply fin_sum v _ _ (by positivity)
  intro i hi
  rw [map_mul,map_pow]
  exact (mul_le_of_le_one_left (by positivity) (fin_int v _)).trans (pow_le_pow_right₀ h hi)


theorem root_log {x b S t : ℝ} (hx : 0 < x) (hb : 0 < b) (ht : 0 ≤ t)
    (h : b*max x 1 ≤ S) :
    max (t * Real.log x) 0 ≤ t * Real.log S - t * Real.log b := by
  have h₁ := Real.log_le_log (mul_pos hb hx)
    ((mul_le_mul_of_nonneg_left (le_max_left x 1) hb.le).trans h)
  have h₂ := Real.log_le_log hb
    ((le_mul_of_one_le_right hb.le (le_max_right x 1)).trans h)
  rw [Real.log_mul hb.ne' hx.ne'] at h₁
  apply max_le
  · linarith only [mul_le_mul_of_nonneg_left h₁ ht]
  · linarith only [mul_le_mul_of_nonneg_left h₂ ht]

theorem local_root (hz : z ≠ 0) (hp : P ≠ 0) (he : P.eval₂ (Int.castRingHom K) z = 0)
    (v : View K) : up v z ≤ Real.logb 2 (size P) * share v - logAt v P.leadingCoeff := by
  have hl : (P.leadingCoeff : K) ≠ 0 := Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)
  have h2 := Real.log_pos (show 1 < (2:ℝ) by norm_num)
  cases v with
  | inl w =>
    have h := root_log (InfinitePlace.pos_iff.mpr hz) (InfinitePlace.pos_iff.mpr hl)
      (show 0 ≤ (w.mult:ℝ)/((Module.finrank ℚ K : ℝ)*Real.log 2) by positivity) (inf_root w he)
    simp only [up, share, logAt, Real.logb]
    convert h using 1
    · congr 1
      ring
    · ring
  | inr w =>
    have h := root_log (FinitePlace.pos_iff.mpr hz) (FinitePlace.pos_iff.mpr hl)
      (show 0 ≤ 1/((Module.finrank ℚ K : ℝ)*Real.log 2) by positivity) (fin_root w he)
    simp only [up, share, logAt]
    rw [Real.log_one] at h
    convert h using 1
    · congr 1
      ring
    · ring

theorem height_root (hz : z ≠ 0) (hp : P ≠ 0) (he : P.eval₂ (Int.castRingHom K) z = 0) :
    height z ≤ Real.logb 2 (size P) :=
  exact_relation hz (Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)) (local_root hz hp he)

end FirstPrimes.HeightGap
end
