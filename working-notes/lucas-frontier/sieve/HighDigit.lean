import GeneralPowers
import CheckFamilies

/-! Recovery by passing to an earlier recurrence. The sampling stride is
unbounded and need not be supported on the target index. This gives
unbounded valuations of Q, but only for compatible first coefficients.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.HighDigit
open Lucas SplitLucas SplitFamilies TargetEquivalence

variable {P Q u : ℤ} {d n D₀ r : ℕ} {double : Bool}

/-- The first coefficient obtained by raising both roots to d-th powers. -/
def traceAt (P Q : ℤ) (d : ℕ) := V P (-Q) d

theorem mult (P Q : ℤ) (d n : ℕ) :
    W P Q (d*n) = W P Q d * W (traceAt P Q d) (Q^d) n := by
  rw [minus, minus, minus, U_mul, neg_neg]
  rfl

theorem disc (P Q : ℤ) (d : ℕ) :
    traceAt P Q d ^ 2 - 4 * Q^d = (P^2 - 4*Q) * W P Q d ^ 2 := by
  rw [minus]
  simpa only [traceAt,neg_neg,mul_neg,←sub_eq_add_neg] using sampled_discriminant P (-Q) d

/-- The very same witnessing prime works. No coefficient restriction is needed. -/
theorem sample (hd : 0 < d) (hn : 1 < n) (h : Witness P Q (d*n)) :
    Witness (traceAt P Q d) (Q^d) n := by
  obtain ⟨p,pr,delta,ord,odd⟩ := h
  have no : ¬p ∣ (W P Q d).natAbs :=
    fun hit => Nat.not_dvd_of_pos_of_lt hd (lt_mul_of_one_lt_right hd hn) ((ord d).mp hit)
  refine ⟨p,pr,?_,?_,?_⟩
  · rw [disc,Int.natAbs_mul,Int.natAbs_pow]
    exact fun bad => no (pr.dvd_of_dvd_pow ((pr.dvd_mul.mp bad).resolve_left delta))
  · intro j
    have iff := ord (d*j)
    rw [mult,Int.natAbs_mul,pr.dvd_mul,or_iff_right no] at iff
    exact iff.trans ⟨Nat.dvd_of_mul_dvd_mul_left hd,fun h => Nat.mul_dvd_mul_left d h⟩
  · rw [mult,Int.natAbs_mul] at odd
    have nz : (W P Q d).natAbs * (W (traceAt P Q d) (Q^d) n).natAbs ≠ 0 := by
      intro z
      rw [z] at odd
      simp at odd
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz
    rwa [Nat.factorization_mul a b,Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd no,zero_add] at odd

/-- Positive dyadic valuation two or three in Q gives valuation twice
or three times d in the sampled sequence. The required index shrinks. -/
theorem uniform (od : Odd D₀) (sf : Squarefree D₀) (hu : Odd u)
    (shape : Q = parameter D₀ double u) (co : P.gcd Q = 1)
    (real : 4*Q < P^2) (hd : 0 < d) (hn : 1 < n)
    (lo : GeneralFamilies.cutoff D₀ ≤ d*n) :
    Witness (traceAt P Q d) (Q^d) n :=
  sample hd hn (GeneralFamilies.uniform od sf hu shape co real lo)

theorem powers (od : Odd D₀) (sf : Squarefree D₀) (hu : Odd u)
    (shape : Q = parameter D₀ double u) (co : P.gcd Q = 1)
    (real : 4*Q < P^2) (hd : 0 < d) (hn : 1 < n) (hr : 0 < r)
    (lo : CyclicPowers.threshold r D₀ ≤ (d*n)^r) :
    Witness (traceAt P Q d) (Q^d) n :=
  sample hd hn (GeneralPowers.uniform od sf hu shape co real hr lo)

theorem eventual (pos : 0 < Q) (four : 4 ∣ Q) (sixteen : ¬16 ∣ Q) :
    ∃ B : ℕ, ∀ P : ℤ, P.gcd Q = 1 → 4*Q < P^2 →
      ∀ d n : ℕ, 0 < d → 1 < n → B ≤ d*n → Witness (traceAt P Q d) (Q^d) n := by
  obtain ⟨B,h⟩ := GeneralFamilies.eventual pos four sixteen
  exact ⟨B,fun P co hd _ _ h₁ h₂ lo => sample h₁ h₂ (h P co hd _ lo)⟩

theorem four (hu : Odd u) (co : P.gcd Q = 1) (real : 4*Q < P^2)
    (hd : 0 < d) (hn : 1 < n)
    (family : ((Q = 4*u^2 ∨ Q = 12*u^2) ∧ 13 ≤ d*n) ∨
              ((Q = 8*u^2 ∨ Q = 24*u^2) ∧ 25 ≤ d*n)) :
    Witness (traceAt P Q d) (Q^d) n := by
  apply sample hd hn
  rcases family with ⟨h|h,lo⟩|⟨h|h,lo⟩ <;> subst Q
  · exact FourFamilies.four hu co real lo
  · exact FourFamilies.twelve hu co real lo
  · exact FourFamilies.eight hu co real lo
  · exact FourFamilies.twentyFour hu co real lo

/-- Already from the second term, uniformly for every sufficiently large stride. -/
theorem every (hu : Odd u) (co : P.gcd Q = 1) (real : 4*Q < P^2)
    (family : ((Q = 4*u^2 ∨ Q = 12*u^2) ∧ 7 ≤ d) ∨
              ((Q = 8*u^2 ∨ Q = 24*u^2) ∧ 13 ≤ d)) :
    ∀ n : ℕ, 1 < n → Witness (traceAt P Q d) (Q^d) n := by
  intro n hn
  have lower := Nat.mul_le_mul_left d (show 2 ≤ n from hn)
  rcases family with ⟨eq,h⟩|⟨eq,h⟩
  · exact four hu co real (by omega) hn (.inl ⟨eq,by omega⟩)
  · exact four hu co real (by omega) hn (.inr ⟨eq,by omega⟩)

#print axioms sample
#print axioms uniform
#print axioms powers
#print axioms eventual
#print axioms four
#print axioms every
end FirstPrimes.HighDigit
