import FirstPrimes.Transfer

/-! Passing from a term at index r*n to the sequence sampled every r
steps. This direction requires no assumption on the primes dividing r. -/

namespace FirstPrimes.Lucas

variable {P C : ℤ} {q r n : ℕ}

/-- A strict primitive divisor of the original term at r*n is a strict
primitive divisor at n in the sampled recurrence. Every power of the
prime has exactly the same divisibility test in the two terms. -/
theorem primitive_sample (hr : 0 < r) (hn : 1 < n)
    (h : PrimitiveAt P C q (r*n)) :
    PrimitiveAt (V P C r) (-(-C)^r) q n ∧
      ∀ k : ℕ, (q : ℤ)^k ∣ U P C (r*n) ↔
        (q : ℤ)^k ∣ U (V P C r) (-(-C)^r) n := by
  obtain ⟨hq,hD,hd,first⟩ := h
  have prime := Nat.prime_iff_prime_int.mp hq
  have early : ¬ (q : ℤ) ∣ U P C r :=
    first r hr (lt_mul_of_one_lt_right hr hn)
  rw [U_mul] at hd
  refine ⟨⟨hq,?_,(prime.dvd_or_dvd hd).resolve_left early,?_⟩,?_⟩
  · rw [sampled_discriminant]
    exact fun bad => early (prime.dvd_of_dvd_pow ((prime.dvd_or_dvd bad).resolve_left hD))
  · intro j hj hjn hit
    apply first (r*j) (Nat.mul_pos hr hj) (Nat.mul_lt_mul_of_pos_left hjn hr)
    rw [U_mul]
    exact dvd_mul_of_dvd_right hit _
  · intro k
    rw [U_mul]
    exact ⟨prime.pow_dvd_of_dvd_mul_left k early, fun hit => dvd_mul_of_dvd_right hit _⟩

/-- In particular odd multiplicity survives arbitrary sampling at every
index n greater than one. See odd_transfer for the opposite direction. -/
theorem odd_sample (hr : 0 < r) (hn : 1 < n)
    (h : OddAt P C q (r*n)) : OddAt (V P C r) (-(-C)^r) q n := by
  obtain ⟨hpr,k,hd,hnd⟩ := h
  obtain ⟨hpr',e⟩ := primitive_sample hr hn hpr
  exact ⟨hpr',k,(e _).mp hd,fun bad => hnd ((e _).mpr bad)⟩

/-- Exact equivalence when the sampling step introduces no new index primes. -/
theorem odd_sample_iff (hr : 0 < r) (hn : 1 < n) (hs : Supported r n) :
    OddAt P C q (r*n) ↔ OddAt (V P C r) (-(-C)^r) q n :=
  ⟨odd_sample hr hn, odd_transfer hr (by omega) hs⟩

/-- One threshold for the original Fibonacci sequence gives infinitely
many sampled families. The parameter C here uses the plus convention. -/
theorem fibonacci_sample (tail : ∀ i : ℕ, 13 ≤ i → ∃ p : ℕ, OddAt 1 1 p i)
    (hr : 0 < r) (hn : 1 < n) (hi : 13 ≤ r*n) :
    ∃ p : ℕ, OddAt (V 1 1 r) (-(-(1 : ℤ))^r) p n := by
  obtain ⟨p,hp⟩ := tail (r*n) hi
  exact ⟨p,odd_sample hr hn hp⟩

end FirstPrimes.Lucas
