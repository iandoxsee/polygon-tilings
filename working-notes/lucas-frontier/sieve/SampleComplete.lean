import SampleSigns
import SampleCoefficient

/-! Unconditional arithmetic consequences of failure in §1 of split-four.md.
The real-root argument allows either sign of the first coefficient.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SplitReturn
open FirstPrimes.Lucas FirstPrimes.CyclotomicValuation FirstPrimes.SplitLucas
open FirstPrimes.TargetEquivalence NumberTheorySymbols

variable {P C Q : ℤ} {p n : ℕ}

theorem reflect_trace (P C : ℤ) (d : ℕ) :
    V (-P) C d = (-1:ℤ)^d * V P C d := by
  induction d using Nat.twoStepInduction with
  | zero => simp [V]
  | one => simp [V]
  | more i h g =>
    rw [V.eq_3,V.eq_3,h,g,pow_succ _ (i+1),pow_succ _ i]
    ring

/-- Reflecting the first coefficient leaves all absolute denominators
unchanged. At odd sampling depth the two numerators acquire the same
sign, since their indices have the same parity. -/
theorem reflect_sample (law : SampleLaw P C) : SampleLaw (-P) C := by
  intro d p i j hd hp op pi pj eq
  obtain ⟨ne,e⟩ := law d p i j hd hp op pi pj eq
  unfold T at ne e ⊢
  rw [reflect_trace]
  rcases Nat.even_or_odd d with even|odd
  · rw [even.neg_one_pow,one_mul]
    exact ⟨ne,e⟩
  rw [odd.neg_one_pow,neg_one_mul,reflect_abs,reflect,reflect,
    jacobiSym.mul_left,jacobiSym.mul_left]
  have sign : (-1:ℤ)^(i+1) = (-1:ℤ)^(j+1) := by
    by_cases o : Odd (i+1)
    · have o' : Odd (j+1) := by rw [Nat.odd_iff] at o ⊢; omega
      rw [o.neg_one_pow,o'.neg_one_pow]
    · have a := Nat.not_odd_iff_even.mp o
      have b : Even (j+1) := by rw [Nat.even_iff] at a ⊢; omega
      rw [a.neg_one_pow,b.neg_one_pow]
  exact ⟨mul_ne_zero (jacobiSym.ne_zero (by simp [Int.gcd_eq_natAbs])) ne,
    by rw [sign,e]⟩

theorem sampleLaw_signed (hp : P ≠ 0) (cop : IsCoprime P C)
    (four : 4 ∣ C) (disc : 0 < P^2+4*C) : SampleLaw P C := by
  rcases lt_or_gt_of_ne hp with h|h
  · have law := sampleLaw coefficient (neg_pos.mpr h) cop.neg_left four (by rwa [neg_sq])
    simpa only [neg_neg] using reflect_sample law
  · exact sampleLaw coefficient h cop four disc

theorem failure_coprime_complete (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) (fail : ¬Witness P Q n)
    (prime : p.Prime) (pn : p ∣ n) : ¬ (p:ℤ) ∣ signedPart P (-Q) n := by
  have law := sampleLaw_signed hp (Int.isCoprime_iff_gcd_eq_one.mpr co).neg_right
    (Int.dvd_neg.mpr hq) (by omega)
  exact failure_coprime co hp hd hq law hn fail prime pn

theorem failure_square_complete (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) (fail : ¬Witness P Q n) :
    ∃ y : ℕ, (signedPart P (-Q) n).natAbs = y^2 := by
  have law := sampleLaw_signed hp (Int.isCoprime_iff_gcd_eq_one.mpr co).neg_right
    (Int.dvd_neg.mpr hq) (by omega)
  exact failure_square co hp hd hq law hn fail

#print axioms sampleLaw_signed
#print axioms failure_coprime_complete
#print axioms failure_square_complete
end FirstPrimes.SplitReturn
