import SignedFactors

/-! Integer alternative to the local valuation transfer. A hit at the
earlier index m makes the discriminant of the sampled sequence divisible by
p². This allows us to use the repeated-root expression modulo p² and prove
the exact valuation without constructing a characteristic-zero local field. -/

namespace FirstPrimes.CyclotomicValuation
open FirstPrimes.Lucas FirstPrimes.CycloOrder

theorem near_repeated (X C : ℤ) (j : ℕ) :
    X ^ 2 + 4*C ∣ 2 ^ j * X * U X C j - 2*j*X^j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more i h k =>
    rw [U.eq_3]
    have eq : 2 ^ (i+2) * X * (X * U X C i.succ + C * U X C i) -
        2 * ((i+2 : ℕ) : ℤ) * X ^ (i+2) =
        2*X*(2 ^ (i+1)*X*U X C (i+1) - 2*((i+1 : ℕ):ℤ)*X^(i+1)) +
        4*C*(2 ^ i*X*U X C i - 2*i*X^i) + 2*i*X^i*(X^2+4*C) := by
      push_cast
      rw [Nat.succ_eq_add_one]
      ring
    rw [eq]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right k _) (dvd_mul_of_dvd_right h _))
      (dvd_mul_left _ _)

variable {P C Q X : ℤ} {n p : ℕ}

theorem odd_not_dvd_two (hp : p.Prime) (ho : Odd p) : ¬ p ∣ 2 := by
  intro g
  have := Nat.le_of_dvd (by decide : 0 < 2) g
  have := hp.one_lt
  obtain ⟨k,hk⟩ := ho
  omega

theorem no_square_sample (hp : p.Prime) (ho : Odd p) (hx : ¬ (p:ℤ) ∣ X)
    (hd : (p:ℤ)^2 ∣ X^2 + 4*C) : ¬ (p:ℤ)^2 ∣ U X C p := by
  intro sq
  have dv := hd.trans (near_repeated X C p)
  have bad := (dvd_sub_right (dvd_mul_of_dvd_right sq (2 ^ p * X))).mp dv
  rw [pow_two, mul_comm (2:ℤ), mul_assoc, mul_dvd_mul_iff_left
    (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)] at bad
  have pr := Nat.prime_iff_prime_int.mp hp
  have h2 : ¬ (p:ℤ) ∣ 2 := by exact_mod_cast odd_not_dvd_two hp ho
  exact hx (pr.dvd_of_dvd_pow ((pr.dvd_or_dvd bad).resolve_left h2))

/-- No local-ring or unramifiedness hypothesis. -/
theorem integer_old (hn : 1 < n) (hp : p.Prime) (ho : Odd p)
    (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hd : ¬ (p:ℤ) ∣ P^2+4*C) (hit : (p:ℤ) ∣ signedPart P C n)
    (index : p ∣ n) :
    (p:ℤ) ∣ U P C (n/p) ∧ ¬ (p:ℤ)^2 ∣ signedPart P C n := by
  letI : Fact p.Prime := ⟨hp⟩
  let F := AlgebraicClosure (ZMod p)
  obtain ⟨a,b,hs,ht⟩ := roots F P C
  have hfac : Factors P C (signedPart P C) := signed_factors cp nz
  have neq : a - b ≠ 0 := by
    intro e
    apply hd
    rw [← CharP.intCast_eq_zero_iff F p]
    push_cast
    rw [← hs, show (C:F) = -(a*b) by rw [ht,neg_neg]]
    linear_combination (a-b)*e
  have low : a^(n/p) = b^(n/p) := by
    apply (frobenius F p).injective
    rw [frobenius_def, frobenius_def, ← pow_mul, ← pow_mul, Nat.div_mul_cancel index]
    exact power_eq hfac hn hit a b hs ht
  have old : (p:ℤ) ∣ U P C (n/p) := by
    rw [← CharP.intCast_eq_zero_iff F p]
    apply (mul_eq_zero.mp _).resolve_left neq
    rw [(binet P C a b hs ht (n/p)).1, low, sub_self]
  have hv : ¬ (p:ℤ) ∣ V P C (n/p) := by
    intro e
    have z := (CharP.intCast_eq_zero_iff F p _).mpr e
    rw [(binet P C a b hs ht (n/p)).2, low, ← two_mul] at z
    have h2 : (2:F) ≠ 0 := by
      exact_mod_cast mt (CharP.cast_eq_zero_iff F p 2).mp (odd_not_dvd_two hp ho)
    exact (mul_ne_zero_iff.mp (unit_roots hfac hn cp hit a b hs ht)).2
      (pow_eq_zero ((mul_eq_zero.mp z).resolve_left h2))
  have hn0 : 0 < n := by omega
  have div := cofactor hfac hn (nz n hn0) (Nat.div_mul_cancel index).symm
    (Nat.div_lt_self hn0 hp.one_lt)
  refine ⟨old, fun bad => no_square_sample hp ho hv ?_ (bad.trans div)⟩
  rw [sampled_discriminant]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd old 2) _


open FirstPrimes.LucasTarget FirstPrimes.TargetFactors Finset

theorem signed_ne (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) : 0 < (signedPart P C n).natAbs := by
  have fac : Factors P C (signedPart P C) := signed_factors cp nz
  have ne := nz n (by omega)
  rw [factor_split fac hn] at ne
  exact Int.natAbs_pos.mpr (mul_ne_zero_iff.mp ne).1

theorem power_iff_valuation {x : ℕ} (k : ℕ) (hx : x ≠ 0) :
    (∃ y : ℕ, x = y^k) ↔ ∀ p : ℕ, p.Prime → k ∣ x.factorization p := by
  constructor
  · rintro ⟨y, rfl⟩ p _
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  · intro h
    refine ⟨∏ p ∈ x.factorization.support, p ^ (x.factorization p / k), ?_⟩
    rw [← prod_pow]
    apply Eq.trans (Nat.factorization_prod_pow_eq_self hx).symm
    apply prod_congr rfl
    intro p hp
    have pp := (Nat.mem_primeFactors.mp (show p ∈ x.primeFactors from by
      rw [← Nat.support_factorization]; exact hp)).1
    rw [← pow_mul, Nat.div_mul_cancel (h p pp)]

theorem remove_pos {x : ℕ} (b : ℕ) (hx : 0 < x) : 0 < remove x b :=
  Nat.div_pos (Nat.gcd_le_left _ hx) (Nat.gcd_pos_of_pos_left _ hx)

/-- Exactly remove the old primes and an arbitrary finite set of excluded
primes M. A perfect k-th power remains iff every retained primitive
valuation is a multiple of k. No restriction on n beyond n > 1. -/
theorem removed_power_iff (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) {M : ℕ} (hm : 0 < M) (k : ℕ) :
    (∃ y : ℕ, remove (signedPart P C n).natAbs (M*n) = y^k) ↔
    ∀ p : ℕ, PrimitiveAt P C p n → ¬ p ∣ M → k ∣ (U P C n).natAbs.factorization p := by
  have fac : Factors P C (signedPart P C) := signed_factors cp nz
  have ne := signed_ne cp nz hn
  have nn : 0 < n := by omega
  have un := nz n nn
  rw [power_iff_valuation k (remove_pos _ ne).ne']
  constructor
  · intro h p pri ex
    have pp := pri.1
    letI : Fact p.Prime := ⟨pp⟩
    have free := index_free nn pri
    have d := hits_last fac hn pri
    have good : ¬ p ∣ M*n := fun dv => (pp.dvd_mul.mp dv).elim ex free
    have a := h p pp
    rwa [remove_valuation ne (mul_pos hm nn) pp, if_neg good,
      ← multiplicity fac hn un cp d free] at a
  · intro h p pp
    letI : Fact p.Prime := ⟨pp⟩
    rw [remove_valuation ne (mul_pos hm nn) pp]
    split
    next => exact dvd_zero _
    next good =>
      have free : ¬ p ∣ n := fun g => good (dvd_mul_of_dvd_right g _)
      have ex : ¬ p ∣ M := fun g => good (dvd_mul_of_dvd_left g _)
      by_cases hit : p ∣ (signedPart P C n).natAbs
      · have d := Int.natCast_dvd.mpr hit
        obtain ⟨a,b⟩ := primitive fac hn un cp d free
        have pri : PrimitiveAt P C p n := ⟨pp, a, (b n).mpr dvd_rfl,
          fun j hj lt bad => lt.not_ge (Nat.le_of_dvd hj ((b j).mp bad))⟩
        rw [← multiplicity fac hn un cp d free]
        exact h p pri ex
      · rw [Nat.factorization_eq_zero_of_not_dvd hit]
        exact dvd_zero _

/-- The exact square criterion for all coprime nonvanishing Lucas sequences.
This generalizes the criterion with positivity in FirstPrimes.TargetFactors. -/
theorem signed_square_iff (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) :
    (∃ p : ℕ, OddAt P C p n) ↔ ¬ IsSquare (remove (signedPart P C n).natAbs n) := by
  have h := removed_power_iff cp nz hn (by decide : 0 < 1) 2
  rw [one_mul] at h
  have sq (x : ℕ) : IsSquare x ↔ ∃ y : ℕ, x = y^2 := by simp [IsSquare, sq]
  rw [sq, h]
  constructor
  · rintro ⟨p, pri, odd⟩ all
    have o := (exact_odd pri.1 (nz n (by omega))).mp odd
    exact (Nat.not_even_iff_odd.mpr o) (even_iff_two_dvd.mpr (all p pri pri.1.not_dvd_one))
  · intro bad
    push_neg at bad
    obtain ⟨p, pri, _, no⟩ := bad
    exact ⟨p, pri, (exact_odd pri.1 (nz n (by omega))).mpr
      (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp no))⟩

#print axioms integer_old
#print axioms removed_power_iff
#print axioms signed_square_iff
end FirstPrimes.CyclotomicValuation
