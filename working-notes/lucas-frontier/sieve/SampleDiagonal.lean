import SupportReduction

/-! Distinguishing pointwise eventuality over samples from a uniform bound. -/
namespace FirstPrimes.IndexReduction
open FirstPrimes.Lucas

variable {P C : ℤ}

/-- Each sample may use its own cutoff, even on the supported indices. -/
def SampleTails (P C : ℤ) : Prop :=
  ∀ r : ℕ, 0 < r → ∃ B : ℕ, ∀ i, B < i → NoRepeat i → Supported r i →
    SampleWitness P C r i

/-- There are failures with both coordinates arbitrarily large at once. -/
def Diagonal (P C : ℤ) : Prop :=
  ∀ M : ℕ, ∃ r i, M < r ∧ M < i ∧ 1 < i ∧ NoRepeat i ∧
    Supported r i ∧ ¬ SampleWitness P C r i

theorem samples_of_tail (h : Tail P C) : SampleTails P C := by
  obtain ⟨B,hB⟩ := h
  intro r hr
  refine ⟨max 1 B,?_⟩
  intro i hi _ hs
  have hi' := (le_max_left _ _).trans_lt hi
  have hbi := (le_max_right _ _).trans_lt hi
  exact (witness_iff hr hi' hs).mp (hB _ (hbi.trans_le (Nat.le_mul_of_pos_left i hr)))

theorem bounded_samples (h : SampleTails P C) (M : ℕ) :
    ∃ B : ℕ, ∀ r, 0 < r → r ≤ M → ∀ i, B < i → NoRepeat i → Supported r i →
      SampleWitness P C r i := by
  induction M with
  | zero => exact ⟨0,fun r hr hr' => by omega⟩
  | succ M ih =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨B,hB⟩ := h (M+1) (by omega)
    refine ⟨max A B,?_⟩
    intro r hr hr' i hi hf hs
    rcases Nat.eq_or_lt_of_le hr' with e|l
    · subst r
      exact hB i ((le_max_right _ _).trans_lt hi) hf hs
    exact hA r hr (Nat.le_of_lt_succ l) i ((le_max_left _ _).trans_lt hi) hf hs

theorem diagonal_failure (h : Diagonal P C) : ¬ Tail P C := by
  rintro ⟨B,hB⟩
  obtain ⟨r,i,hr,hi,hi',_,hs,hbad⟩ := h B
  have hr' : 0 < r := by omega
  exact hbad ((witness_iff hr' hi' hs).mp (hB _ (hi.trans_le (Nat.le_mul_of_pos_left i hr'))))

theorem failure_diagonal (fixed : FixedSupports P C) (samples : SampleTails P C)
    (h : ¬ Tail P C) : Diagonal P C := by
  have hinf : ¬ (BadSupports P C).Finite := fun hf => h (tail_iff.mpr ⟨fixed,hf⟩)
  intro M
  obtain ⟨B,hB⟩ := bounded_samples samples M
  have hlarge : ∃ i, i ∈ BadSupports P C ∧ max M B < i := by
    by_contra! hsmall
    exact hinf ((Set.finite_Iic (max M B)).subset fun i hi => Set.mem_Iic.mpr (hsmall i hi))
  obtain ⟨i,⟨hi,hf,r,hr,hs,hbad⟩,hle⟩ := hlarge
  refine ⟨r,i,?_,(le_max_left _ _).trans_lt hle,hi,hf,hs,hbad⟩
  by_contra! hle'
  exact hbad (hB r hr hle' i ((le_max_right _ _).trans_lt hle) hf hs)

/-- A complete decomposition, including the residual joint obstruction. -/
theorem tail_iff_no_diagonal :
    Tail P C ↔ FixedSupports P C ∧ SampleTails P C ∧ ¬ Diagonal P C := by
  constructor
  · intro h
    exact ⟨(tail_iff.mp h).1,samples_of_tail h,fun hd => diagonal_failure hd h⟩
  rintro ⟨fixed,samples,nd⟩
  by_contra h
  exact nd (failure_diagonal fixed samples h)

/-- A squarefree tail for every admissible sequence, even with different
cutoffs, implies the needed hypothesis on individual samples. -/
theorem family_implies_samples
    (pointwise : ∀ P C, Admissible P C → ∃ B : ℕ, ∀ i, B < i → NoRepeat i → Witness P C i)
    (h : Admissible P C) : SampleTails P C := by
  intro r hr
  obtain ⟨B,hB⟩ := pointwise _ _ (sample h hr)
  exact ⟨B,fun i hi hf _ => hB i hi hf⟩

end FirstPrimes.IndexReduction
