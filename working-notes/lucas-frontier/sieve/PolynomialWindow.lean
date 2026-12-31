import Escape
import Mathlib.Data.Nat.Squarefree
import FirstOccurrenceTail
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-! Sampling windows for one fixed Lucas sequence (C = -Q).
The height bound of fourth-full.md and the sharper bound for certain
families are separate, explicit hypotheses. The cutoff is uniform in
the stride t, even though the sampled coefficients depend on t.

Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.IndexReduction
open FirstPrimes.Lucas

/-- At all sufficiently large squarefree indices test precisely those
positive strides supported on the index that lie in the stated range. -/
def SampleWindow (P C : ℤ) (L : ℕ → ℕ) : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M < m → NoRepeat m →
    ∀ t : ℕ, 0 < t → Supported t m → t ≤ L m → SampleWitness P C t m

/-- A bound for the stride at every sufficiently late failure. The field
x.i is the squarefree part rad(x.n), as specified by the conditions
NoRepeat, divisibility, and equality of prime supports in Failure. -/
def FailureCap (P C : ℤ) (L : ℕ → ℕ) : Prop :=
  ∃ B : ℕ, ∀ x : Failure P C, B < x.n → x.n / x.i ≤ L x.i

variable {P C : ℤ} {L L' : ℕ → ℕ}

theorem Failure.stride_pos (x : Failure P C) : 0 < x.n / x.i :=
  Nat.div_pos x.i_le_n (Nat.zero_lt_of_lt x.support.1)

theorem Failure.supported_stride (x : Failure P C) : Supported (x.n / x.i) x.i :=
  fun p hp hd => x.same p hp (hd.trans (Nat.div_dvd_of_dvd x.divides))

/-- A cap itself forces the radical to grow, without a separate
fixed-support theorem. No monotonicity of the cap is needed. -/
theorem FailureCap.radical_escapes (h : FailureCap P C L) (M : ℕ) :
    ∃ B : ℕ, ∀ x : Failure P C, B < x.n → M < x.i := by
  obtain ⟨B,hB⟩ := h
  refine ⟨max B ((Finset.range (M+1)).sup (fun i => L i * i)),?_⟩
  intro x hn
  by_contra! hi
  have ht := hB x ((le_max_left _ _).trans_lt hn)
  have le : x.n ≤ L x.i * x.i := by
    simpa only [Nat.div_mul_cancel x.divides] using Nat.mul_le_mul_right x.i ht
  exact (not_lt_of_ge (le.trans (Finset.le_sup (f := fun i => L i*i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))) ((le_max_right _ _).trans_lt hn)

theorem FailureCap.enlarge (h : FailureCap P C L)
    (le : ∃ M, ∀ m, M < m → L m ≤ L' m) : FailureCap P C L' := by
  obtain ⟨M,hM⟩ := le
  obtain ⟨A,hA⟩ := h.radical_escapes M
  obtain ⟨B,hB⟩ := h
  exact ⟨max A B,fun x hn => (hB x ((le_max_right _ _).trans_lt hn)).trans
    (hM _ (hA x ((le_max_left _ _).trans_lt hn)))⟩

/-- Exact conversion of a stride cap into a sampled squarefree problem. -/
theorem tail_iff_window (cap : FailureCap P C L) :
    Tail P C ↔ SampleWindow P C L := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨max 1 B,fun m hm _ t ht hs _ => ?_⟩
    apply (witness_iff ht ((le_max_left _ _).trans_lt hm) hs).mp
    exact hB _ (((le_max_right _ _).trans_lt hm).trans_le (Nat.le_mul_of_pos_left m ht))
  rintro ⟨M,hM⟩
  obtain ⟨A,hA⟩ := cap.radical_escapes M
  obtain ⟨B,hB⟩ := cap
  refine ⟨max 1 (max A B),?_⟩
  intro n hn
  by_contra bad
  obtain ⟨x,rfl⟩ := failure_at ((le_max_left _ _).trans_lt hn) bad
  have hi := hA x ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hn))
  have ht := hB x ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hn))
  have hw := hM _ hi x.support.2.1 _ x.stride_pos x.supported_stride ht
  have good := (witness_iff x.stride_pos x.support.1 x.supported_stride).mpr hw
  rw [Nat.div_mul_cancel x.divides] at good
  exact x.bad good

/-- Input from fourth-full.md, with both denominators cleared and
natural logarithms. The constant and the index threshold may depend
on the original coefficients. -/
def FourthHeight (P C : ℤ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∃ B : ℕ, ∀ x : Failure P C, B < x.n →
    ((x.n / x.i : ℕ) : ℝ) * (Real.log x.p)^2 ≤
      A * (x.p : ℝ)^2 * (Nat.totient x.i : ℝ)

noncomputable def logFactor : ℝ := 1 + 1 / Real.log 2

/-- The largest prime q may be much smaller than m. This log estimate
costs a fixed factor, and works even for q = 2. -/
theorem compare_logs {q m : ℝ} (hq : 2 ≤ q) (hm : q ≤ m) :
    q * Real.log m ≤ logFactor * m * Real.log q := by
  have hq0 : 0 < q := by linarith
  have hm0 : 0 < m := hq0.trans_le hm
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) hq
  have h := Real.log_le_sub_one_of_pos (div_pos hm0 hq0)
  rw [Real.log_div hm0.ne' hq0.ne'] at h
  have aux := mul_le_mul_of_nonneg_left h hq0.le
  rw [mul_sub q (m/q),mul_div_cancel₀ _ hq0.ne'] at aux
  have h₁ : q * Real.log m ≤ m * Real.log q + m := by
    nlinarith only [aux,hq0,mul_le_mul_of_nonneg_right hm (h₂.le.trans hl)]
  apply h₁.trans
  have he : 1 ≤ 1/Real.log 2 * Real.log q := by
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ h₂).mpr (by simpa using hl)
  unfold logFactor
  nlinarith only [mul_le_mul_of_nonneg_left he hm0.le]

/-- A concrete window retaining the logarithmic savings. -/
noncomputable def logWindow (D : ℝ) (m : ℕ) : ℕ :=
  ⌊D * (m:ℝ)^2 * (Nat.totient m : ℝ) / (Real.log m)^2⌋₊

theorem FourthHeight.log_cap (h : FourthHeight P C) :
    ∃ D : ℝ, 0 ≤ D ∧ FailureCap P C (logWindow D) := by
  obtain ⟨A,hA,B,hB⟩ := h
  refine ⟨A * logFactor^2,mul_nonneg hA (sq_nonneg _),B,?_⟩
  intro x hn
  have hq : (2:ℝ) ≤ x.p := by exact_mod_cast x.prime.two_le
  have hm : (x.p:ℝ) ≤ x.i := by exact_mod_cast x.p_le_i
  have hp : 0 < Real.log x.p := Real.log_pos (by linarith)
  have hi : 0 < Real.log x.i := Real.log_pos (by linarith)
  have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith) hi.le) (compare_logs hq hm) 2
  unfold logWindow
  apply (Nat.le_floor_iff' x.stride_pos.ne').mpr
  apply (le_div_iff₀ (pow_pos hi 2)).mpr
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  calc
    _ ≤ A * ((x.p : ℝ) * Real.log x.i)^2 * (Nat.totient x.i : ℝ) := by
      convert mul_le_mul_of_nonneg_right (hB x hn) (sq_nonneg (Real.log x.i)) using 1 <;> ring
    _ ≤ A * (logFactor * (x.i:ℝ) * Real.log x.p)^2 * (Nat.totient x.i : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hA) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- An explicit, coefficient-independent window smaller than m³ by
a logarithmic factor. The onset of the bound can still depend on P,C. -/
noncomputable def reducedWindow (m : ℕ) : ℕ :=
  ⌊(m:ℝ)^2 * (Nat.totient m : ℝ) / Real.log m⌋₊

private theorem log_dominates (D : ℝ) :
    ∃ M : ℕ, ∀ m : ℕ, M < m → D ≤ Real.log m ∧ 1 ≤ Real.log m := by
  obtain ⟨M,hM⟩ := exists_nat_gt (Real.exp (max D 1))
  refine ⟨M,fun m hm => ?_⟩
  have he := Real.log_le_log (Real.exp_pos _) (hM.le.trans (Nat.cast_le.mpr hm.le))
  rw [Real.log_exp] at he
  exact ⟨(le_max_left _ _).trans he,(le_max_right _ _).trans he⟩

theorem FourthHeight.reduced_cap (h : FourthHeight P C) :
    FailureCap P C reducedWindow := by
  obtain ⟨D,_,cap⟩ := h.log_cap
  apply cap.enlarge
  obtain ⟨M,hM⟩ := log_dominates D
  refine ⟨M,fun m hm => ?_⟩
  obtain ⟨hd,hl⟩ := hM m hm
  have hp : 0 < Real.log m := by linarith
  apply Nat.floor_mono
  apply (div_le_div_iff₀ (pow_pos hp 2) hp).mpr
  convert mul_le_mul_of_nonneg_right hd (show 0 ≤
    (m:ℝ)^2 * (Nat.totient m:ℝ) * Real.log m by positivity) using 1 <;> ring

theorem FourthHeight.cubic_cap (h : FourthHeight P C) :
    FailureCap P C (fun m => m^3) := by
  apply h.reduced_cap.enlarge
  obtain ⟨M,hM⟩ := log_dominates 1
  refine ⟨M,fun m hm => ?_⟩
  have hl := (hM m hm).2
  have hp : 0 < Real.log m := by linarith
  have hi : (Nat.totient m : ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
  have he : (m:ℝ)^2 * (Nat.totient m:ℝ) / Real.log m ≤ ((m^3:ℕ):ℝ) := by
    apply (div_le_iff₀ hp).mpr
    rw [Nat.cast_pow]
    calc
      _ ≤ (m:ℝ)^2*m := mul_le_mul_of_nonneg_left hi (sq_nonneg _)
      _ = (m:ℝ)^3 := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hl
  simpa only [Nat.floor_natCast] using Nat.floor_mono he

/-- No appeal to eventuality of each fixed sample is needed here. -/
theorem tail_iff_cubic (h : FourthHeight P C) :
    Tail P C ↔ SampleWindow P C (fun m => m^3) :=
  tail_iff_window h.cubic_cap

theorem tail_iff_reduced (h : FourthHeight P C) :
    Tail P C ↔ SampleWindow P C reducedWindow :=
  tail_iff_window h.reduced_cap

theorem first_tail_iff_cubic (hd : P^2 + 4*C ≠ 0) (h : FourthHeight P C) :
    FirstTail P C ↔ SampleWindow P C (fun m => m^3) :=
  (first_tail_iff hd).trans (tail_iff_cubic h)

theorem Failure.radical (x : Failure P C) :
    x.i = ∏ p ∈ x.n.primeFactors, p := by
  have eq : x.n.primeFactors = x.i.primeFactors := by
    apply Finset.Subset.antisymm _
      (Nat.primeFactors_mono x.divides (Nat.zero_lt_of_lt x.large).ne')
    intro p hp
    obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr
      ⟨hpr,x.same p hpr hdiv,(Nat.zero_lt_of_lt x.support.1).ne'⟩
  rw [eq]
  exact (Nat.prod_primeFactors_of_squarefree
    (Nat.squarefree_iff_prime_squarefree.mpr x.support.2.1)).symm

/-- A bound in the original index, with t and m computed from n. -/
theorem FourthHeight.cubic_bound (h : FourthHeight P C) :
    ∃ B : ℕ, ∀ n : ℕ, B < n → ¬ Witness P C n →
      let m := ∏ p ∈ n.primeFactors, p
      n / m ≤ m^3 := by
  obtain ⟨B,hB⟩ := h.cubic_cap
  refine ⟨max 1 B,fun n hn bad => ?_⟩
  obtain ⟨x,rfl⟩ := failure_at ((le_max_left _ _).trans_lt hn) bad
  simpa only [x.radical] using hB x ((le_max_right _ _).trans_lt hn)

theorem FailureCap.fixed_supports (h : FailureCap P C L) :
    FixedSupports P C := by
  intro K hK
  obtain ⟨B,hB⟩ := h.radical_escapes K
  refine ⟨max 1 B,fun n hn supp => ?_⟩
  by_contra bad
  obtain ⟨x,rfl⟩ := failure_at ((le_max_left _ _).trans_lt hn) bad
  have sub : x.n.primeFactors ⊆ K.primeFactors := by
    intro p hp
    obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpr,supp p hpr hdiv,hK.ne'⟩
  have dv : x.i ∣ K := by
    rw [x.radical]
    exact (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) sub).trans
      (Nat.prod_primeFactors_dvd K)
  exact (Nat.le_of_dvd hK dv).not_gt (hB x ((le_max_right _ _).trans_lt hn))

/-- Threshold one is stronger than the general fourth-power bound.
It excludes even the endpoint t=φ(m). -/
theorem TotientTail.strict_cap (h : TotientTail P C) :
    FailureCap P C (fun m => Nat.totient m - 1) := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,fun x hn => ?_⟩
  have hlt : x.n / x.i < Nat.totient x.i := by
    by_contra! ht
    exact x.bad (hB x.n x.i _ hn x.support.2.1 x.same
      (Nat.mul_div_cancel' x.divides).symm ht)
  change x.n / x.i ≤ Nat.totient x.i - 1
  omega

theorem tail_iff_strict_totient (h : TotientTail P C) :
    Tail P C ↔ SampleWindow P C (fun m => Nat.totient m - 1) :=
  tail_iff_window h.strict_cap

theorem tail_iff_totient (h : TotientTail P C) :
    Tail P C ↔ SampleWindow P C Nat.totient :=
  tail_iff_window (h.strict_cap.enlarge ⟨0,fun _ _ => Nat.sub_le _ _⟩)

theorem first_tail_iff_strict_totient (hd : P^2 + 4*C ≠ 0) (h : TotientTail P C) :
    FirstTail P C ↔ SampleWindow P C (fun m => Nat.totient m - 1) :=
  (first_tail_iff hd).trans (tail_iff_strict_totient h)

/-- Keep the two sequence-dependent thresholds inside the quantifier
over coefficients. No cutoff common to the family is required. -/
theorem family_iff_cubic (family : ℤ → ℤ → Prop)
    (height : ∀ P C, family P C → FourthHeight P C)
    (disc : ∀ P C, family P C → P^2 + 4*C ≠ 0) :
    (∀ P C, family P C → FirstTail P C) ↔
      ∀ P C, family P C → SampleWindow P C (fun m => m^3) := by
  constructor
  · intro tail P C h
    exact (first_tail_iff_cubic (disc P C h) (height P C h)).mp (tail P C h)
  · intro samples P C h
    exact (first_tail_iff_cubic (disc P C h) (height P C h)).mpr (samples P C h)

#print axioms Failure.radical
#print axioms FailureCap.radical_escapes
#print axioms FailureCap.fixed_supports
#print axioms tail_iff_window
#print axioms compare_logs
#print axioms FourthHeight.log_cap
#print axioms FourthHeight.cubic_bound
#print axioms tail_iff_cubic
#print axioms tail_iff_reduced
#print axioms first_tail_iff_cubic
#print axioms tail_iff_strict_totient
#print axioms tail_iff_totient
#print axioms first_tail_iff_strict_totient
#print axioms family_iff_cubic

end FirstPrimes.IndexReduction
