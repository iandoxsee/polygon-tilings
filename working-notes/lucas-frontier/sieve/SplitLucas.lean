import RawDescent
import SignedFactors
import FirstPrimes.TargetEquivalence

/-! Beginning and end of the proof. The arithmetic implication from
OddOutside to the trace tests is an explicit, still open proof obligation.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SplitLucas
open FirstPrimes.Lucas FirstPrimes.CycloOrder FirstPrimes.CyclotomicValuation
open FirstPrimes.TargetEquivalence FirstPrimes.SplitCutoff

def Witness (P Q : ℤ) (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ¬p ∣ (P^2-4*Q).natAbs ∧
    (∀ j : ℕ, p ∣ (W P Q j).natAbs ↔ n ∣ j) ∧
    Odd ((W P Q n).natAbs.factorization p)

def EvenOutside (x : ℤ) (n : ℕ) : Prop :=
  ¬ (2:ℤ) ∣ x ∧ ∀ p : ℕ, p.Prime → ¬p ∣ n → Even (x.natAbs.factorization p)

variable {P Q : ℤ} {n a N D₀ : ℕ}

/-- No parity hypothesis on P. The negative-P case uses the exact
absolute-value identity for the reflected recurrence. -/
theorem nonzero (hp : P ≠ 0) (hd : 4*Q < P^2) (j : ℕ) (hj : 0 < j) :
    U P (-Q) j ≠ 0 := by
  rcases lt_or_gt_of_ne hp with h|h
  · have pos := positive (neg_pos.mpr h) (D := -Q) (by rw [neg_sq]; omega) hj
    rw [reflect] at pos
    intro bad
    rw [bad, mul_zero] at pos
    exact lt_irrefl _ pos
  · exact (positive h (D := -Q) (by omega) hj).ne'

theorem outside (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 2 ∣ Q) (hn : 1<n) (fail : ¬Witness P Q n) :
    EvenOutside (signedPart P (-Q) n) n := by
  have cop := (Int.isCoprime_iff_gcd_eq_one.mpr co).neg_right
  have hf : Factors P (-Q) (signedPart P (-Q)) := signed_factors cop (nonzero hp hd)
  have nz := nonzero hp hd n (by omega)
  constructor
  · intro hit
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have ht : ((2:ℕ):ℤ) ∣ signedPart P (-Q) n := by simpa using hit
    exact (order_test hf hn nz cop ht).1 (by simpa using hq)
  intro p prime good
  by_cases hit : (p:ℤ) ∣ signedPart P (-Q) n
  · haveI : Fact p.Prime := ⟨prime⟩
    obtain ⟨disc,rank⟩ := primitive hf hn nz cop hit good
    have eq := multiplicity hf hn nz cop hit good
    by_contra he
    apply fail
    refine ⟨p,prime,?_,?_,?_⟩
    · rw [← Int.natCast_dvd, sub_eq_add_neg, ← mul_neg]
      exact disc
    · intro j
      rw [minus, ← Int.natCast_dvd]
      exact rank j
    · rw [minus, eq]
      exact Nat.not_even_iff_odd.mp he
  · rw [Int.natCast_dvd] at hit
    rw [Nat.factorization_eq_zero_of_not_dvd hit]
    exact ⟨0,rfl⟩

/-- Precisely the two finite-field constancy statements used after
reciprocity, with their domains. No size bound is a premise. -/
def Tests (K : Type*) [Field K] (a N D₀ : ℕ) [NeZero N] : Prop :=
  ∃ (D M b : ℕ) (t : K), D ∣ D₀ ∧ N.Coprime D ∧ IsPrimitiveRoot t M ∧ Odd M ∧
    (1 < N → M = N*D) ∧ (N = 1 → 3 ∣ M ∧ M ≤ 3*D₀) ∧
    (3 ≤ a → 2^a ≤ 2*2^b) ∧ Odd D ∧ Squarefree D ∧
    (1 < N → OddRaw.Raw K M D N) ∧
    (3 ≤ a → TwoTest K N M (2^b))

variable {K : Type*} [Field K] [CharP K 2] [NeZero N]

theorem excludes (odd : Odd N) (pos : 0 < D₀)
    (large : 4*D₀*(8*∑ d ∈ D₀.divisors, d)^4 ≤ 2^a*N) :
    ¬Tests K a N D₀ := by
  rintro ⟨D,M,b,t,d,cop,hz,om,ml,ms,dy,od,sf,first,second⟩
  apply large.not_gt
  refine cutoff odd pos d cop hz om ml ms rfl dy ?_ second
  intro hn
  have raw := first hn
  rw [ml hn] at raw hz
  exact RawDescent.to_test hz hn odd od sf cop raw

/-- Conditional assembly. 'transfer' must still be proved. -/
theorem witness_of_transfer (co : P.gcd Q = 1) (hp : P ≠ 0)
    (hd : 4*Q < P^2) (hq : 4 ∣ Q) (odd : Odd N) (pos : 0 < D₀)
    (large : 4*D₀*(8*∑ d ∈ D₀.divisors, d)^4 ≤ 2^a*N)
    (transfer : EvenOutside (signedPart P (-Q) (2^a*N)) (2^a*N) → Tests K a N D₀) :
    Witness P Q (2^a*N) := by
  have one : 1 ≤ ∑ d ∈ D₀.divisors, d :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_divisors.mpr pos.ne')
  have h : 1 < 2^a*N := by
    have h1 : 1 ≤ (8*∑ d ∈ D₀.divisors, d)^4 := Nat.one_le_pow _ _ (by omega)
    exact lt_of_lt_of_le (by simpa using
      (show 1 < 4*D₀*1 from by omega).trans_le (Nat.mul_le_mul_left _ h1)) large
  by_contra fail
  exact excludes odd pos large (transfer (outside co hp hd (dvd_trans (by decide) hq) h fail))

#print axioms outside
#print axioms excludes
#print axioms witness_of_transfer
end FirstPrimes.SplitLucas
