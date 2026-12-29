import SampleDiagonal

/-! The finite difference between first occurrence with and without
explicit exclusion of the primes dividing the discriminant. -/
namespace FirstPrimes.IndexReduction
open FirstPrimes.Lucas

def FirstOdd (P C : ℤ) (l n : ℕ) : Prop :=
  l.Prime ∧ (l : ℤ) ∣ U P C n ∧
  (∀ i : ℕ, 0 < i → i < n → ¬ (l : ℤ) ∣ U P C i) ∧
  ∃ k : ℕ, (l : ℤ)^(2*k+1) ∣ U P C n ∧ ¬ (l : ℤ)^(2*k+2) ∣ U P C n

def FirstTail (P C : ℤ) : Prop :=
  ∃ B : ℕ, ∀ n, B < n → ∃ l, FirstOdd P C l n

variable {P C : ℤ}

theorem bounded_primes_stop (P C : ℤ) (M : ℕ) :
    ∃ B : ℕ, ∀ n, B < n → ∀ l, l ≤ M → ¬ FirstOdd P C l n := by
  induction M with
  | zero =>
    refine ⟨0,?_⟩
    intro n hn l hl h
    exact h.1.pos.not_ge hl
  | succ M ih =>
    obtain ⟨B,hB⟩ := ih
    by_cases he : ∃ i, 0 < i ∧ (↑(M+1:ℕ):ℤ) ∣ U P C i
    · obtain ⟨i,hi,hd⟩ := he
      refine ⟨max B i,?_⟩
      intro n hn l hl h
      rcases Nat.eq_or_lt_of_le hl with e|lt
      · subst l
        exact h.2.2.1 i hi ((le_max_right _ _).trans_lt hn) hd
      exact hB n ((le_max_left _ _).trans_lt hn) l (Nat.le_of_lt_succ lt) h
    refine ⟨B,?_⟩
    intro n hn l hl h
    rcases Nat.eq_or_lt_of_le hl with e|lt
    · subst l
      exact he ⟨n,by omega,h.2.1⟩
    exact hB n hn l (Nat.le_of_lt_succ lt) h

theorem first_tail_iff (hd : P^2+4*C ≠ 0) :
    FirstTail P C ↔ Tail P C := by
  constructor
  · rintro ⟨B,hB⟩
    obtain ⟨A,hA⟩ := bounded_primes_stop P C (P^2+4*C).natAbs
    refine ⟨max A B,?_⟩
    intro n hn
    obtain ⟨l,h⟩ := hB n ((le_max_right _ _).trans_lt hn)
    have hl : ¬ (l:ℤ) ∣ P^2+4*C := by
      intro hl
      apply hA n ((le_max_left _ _).trans_lt hn) l _ h
      apply Nat.le_of_dvd (Int.natAbs_pos.mpr hd)
      simpa using Int.natAbs_dvd_natAbs.mpr hl
    exact ⟨l,⟨h.1,hl,h.2.1,h.2.2.1⟩,h.2.2.2⟩
  rintro ⟨B,hB⟩
  refine ⟨B,?_⟩
  intro n hn
  obtain ⟨l,⟨hp,_,hdv,hfirst⟩,hpow⟩ := hB n hn
  exact ⟨l,hp,hdv,hfirst,hpow⟩

theorem first_tail_iff_finite (h : Admissible P C) (fixed : FixedSupports P C) :
    FirstTail P C ↔ (BadSupports P C).Finite :=
  (first_tail_iff h.disc).trans (tail_iff_finite fixed)

theorem first_tail_iff_no_diagonal (h : Admissible P C) (fixed : FixedSupports P C)
    (samples : SampleTails P C) : FirstTail P C ↔ ¬ Diagonal P C := by
  rw [first_tail_iff h.disc,tail_iff_no_diagonal]
  exact ⟨fun h => h.2.2,fun h => ⟨fixed,samples,h⟩⟩

end FirstPrimes.IndexReduction
