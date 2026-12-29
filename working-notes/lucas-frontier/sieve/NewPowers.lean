import IntegerValuation

/-! Integer forms of the two reductions needed for the height argument.

* At arbitrary n, after excluding a finite set containing 2 and the
  discriminant primes, the old contribution is exactly a squarefree gcd.
* At a prime power with prime outside the discriminant, no such exclusions
  are necessary. Failure of the odd-valuation test is exactly a square
  quotient of consecutive terms along the tower. -/

namespace FirstPrimes.CyclotomicValuation
open FirstPrimes.Lucas FirstPrimes.LucasTarget FirstPrimes.CycloOrder Finset
variable {P C : ℤ} {n p M : ℕ}

/-- Every surviving old prime, at any index, occurs once. -/
theorem old_bound (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) (hm : 0 < M) (htwo : 2 ∣ M)
    (hdisc : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ P^2 + 4*C → p ∣ M)
    (hp : p.Prime) (index : p ∣ n) :
    (remove (signedPart P C n).natAbs M).factorization p ≤ 1 := by
  have ne := signed_ne cp nz hn
  rw [remove_valuation ne hm hp]
  split
  next => exact Nat.zero_le _
  next ex =>
    have odd := hp.odd_of_ne_two (fun e => ex (e.symm ▸ htwo))
    by_contra! many
    have ds := (hp.pow_dvd_iff_le_factorization ne.ne').mpr
      (show 2 ≤ (signedPart P C n).natAbs.factorization p from many)
    have hit := Int.natCast_dvd.mpr ((dvd_pow_self p (by decide : 2 ≠ 0)).trans ds)
    apply (integer_old hn hp odd cp nz (mt (hdisc p hp) ex) hit index).2
    rw [← Nat.cast_pow, Int.natCast_dvd]
    exact ds

/-- If all retained primitive valuations are divisible by k, the
retained factor is a k-th power times the squarefree part contributed
by old primes. Here M can include any further primes we wish to ignore. -/
theorem old_times_power (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) (hm : 0 < M) (htwo : 2 ∣ M)
    (hdisc : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ P^2 + 4*C → p ∣ M)
    {k : ℕ} (all : ∀ p : ℕ, PrimitiveAt P C p n → ¬ p ∣ M →
      k ∣ (U P C n).natAbs.factorization p) :
    let A := remove (signedPart P C n).natAbs M
    Squarefree (A.gcd n) ∧ ∃ y : ℕ, A = A.gcd n * y^k := by
  let A := remove (signedPart P C n).natAbs M
  have hn0 : 0 < n := by omega
  have ne := signed_ne cp nz hn
  have ha : 0 < A := remove_pos M ne
  have hg := (Nat.gcd_pos_of_pos_left n ha).ne'
  have bound {p : ℕ} (hp : p.Prime) (d : p ∣ n) := old_bound cp nz hn hm htwo hdisc hp d
  constructor
  · rw [Nat.squarefree_iff_factorization_le_one hg]
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_gcd ha.ne' hn0.ne', Finsupp.inf_apply]
      by_cases d : p ∣ n
      · exact inf_le_of_left_le (bound hp d)
      · rw [Nat.factorization_eq_zero_of_not_dvd d]
        exact inf_le_of_right_le (Nat.zero_le _)
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  · obtain ⟨y, ey⟩ := (removed_power_iff cp nz hn hm k).mpr all
    refine ⟨y, ?_⟩
    rw [← ey]
    apply Nat.eq_of_factorization_eq ha.ne' (mul_ne_zero hg (remove_pos _ ne).ne')
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_mul hg (remove_pos _ ne).ne', Finsupp.add_apply,
        Nat.factorization_gcd ha.ne' hn0.ne', Finsupp.inf_apply,
        remove_valuation ne (mul_pos hm hn0) hp]
      by_cases d : p ∣ n
      · rw [if_pos (dvd_mul_of_dvd_right d _), add_zero]
        exact (inf_eq_left.mpr ((bound hp d).trans
          (hp.factorization_pos_of_dvd hn0.ne' d))).symm
      · rw [Nat.factorization_eq_zero_of_not_dvd d, inf_eq_right.mpr (Nat.zero_le _),
          zero_add]
        simp only [hp.dvd_mul, or_iff_left d]
        exact remove_valuation ne hm hp
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
        Nat.factorization_eq_zero_of_not_prime _ hp]

theorem prime_power_quotient (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (a : ℕ) :
    U P C (p^(a+1)) = signedPart P C (p^(a+1)) * U P C (p^a) := by
  have hn := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero a)
  have exc : p^(a+1) ∉ (p^(a+1)).properDivisors.erase 1 :=
    fun h => Nat.self_notMem_properDivisors (mem_erase.mp h).2
  have low : (p^(a+1)).properDivisors = (p^a).divisors := by
    rw [Nat.properDivisors_prime_pow hp, Nat.divisors_prime_pow hp]
  rw [signed_factors cp nz _ (pow_pos hp.pos (a+1)), ← Nat.insert_self_properDivisors
    (pow_ne_zero _ hp.ne_zero), erase_insert_of_ne hn.ne', prod_insert exc, low,
    ← signed_factors cp nz _ (pow_pos hp.pos a)]

theorem no_old_prime_power (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (hd : ¬ (p:ℤ) ∣ P^2+4*C) (a : ℕ) :
    ¬ p ∣ (signedPart P C (p^(a+1))).natAbs := by
  letI : Fact p.Prime := ⟨hp⟩
  let F := AlgebraicClosure (ZMod p)
  obtain ⟨u,v,hs,ht⟩ := roots F P C
  have fac : Factors P C (signedPart P C) := signed_factors cp nz
  intro hit
  have eq : u = v := by
    apply (iterateFrobenius F p (a+1)).injective
    rw [iterateFrobenius_def, iterateFrobenius_def]
    exact power_eq fac (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero a)) (Int.natCast_dvd.mpr hit)
      u v hs ht
  apply hd
  rw [← CharP.intCast_eq_zero_iff F p]
  push_cast
  rw [← hs, show (C:F) = -(u*v) by rw [ht,neg_neg], eq]
  ring

/-- At every p^(a+1), not just p², the existence of a witness
is exactly the failure of this square quotient identity. -/
theorem tower_iff (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (hd : ¬ (p:ℤ) ∣ P^2+4*C) (a : ℕ) :
    (∃ q : ℕ, OddAt P C q (p^(a+1))) ↔
    ¬ ∃ y : ℕ, (U P C (p^(a+1))).natAbs = y^2 * (U P C (p^a)).natAbs := by
  have hn := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero a)
  have cop := (hp.coprime_iff_not_dvd.mpr (no_old_prime_power cp nz hp hd a)).symm
  rw [signed_square_iff cp nz hn, remove, (cop.pow_right (a+1) |>.pow_right _).gcd_eq_one,
    Nat.div_one, prime_power_quotient cp nz hp a, Int.natAbs_mul]
  apply not_congr
  have h0 := Int.natAbs_ne_zero.mpr (nz _ (pow_pos hp.pos a))
  simp [IsSquare, sq, mul_left_inj' h0]

/-- For n=M*p^a, the prime p could occur in the cyclotomic factor only
if it divides the discriminant or already occurs by index M. -/
theorem avoid_support (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (hd : ¬ (p:ℤ) ∣ P^2+4*C) (hm : ¬ (p:ℤ) ∣ U P C M)
    {a : ℕ} (hn : 1 < M*p^a) : ¬ p ∣ (signedPart P C (M*p^a)).natAbs := by
  letI : Fact p.Prime := ⟨hp⟩
  let F := AlgebraicClosure (ZMod p)
  obtain ⟨u,v,hs,ht⟩ := roots F P C
  have fac : Factors P C (signedPart P C) := signed_factors cp nz
  intro hit
  have diff : u - v ≠ 0 := by
    intro e
    apply hd
    rw [← CharP.intCast_eq_zero_iff F p]
    push_cast
    rw [← hs, show (C:F) = -(u*v) by rw [ht,neg_neg], sub_eq_zero.mp e]
    ring
  have eq : u^M = v^M := by
    apply (iterateFrobenius F p a).injective
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_mul]
    exact power_eq fac hn (Int.natCast_dvd.mpr hit) u v hs ht
  apply hm
  rw [← CharP.intCast_eq_zero_iff F p]
  apply (mul_eq_zero.mp _).resolve_left diff
  rw [(binet P C u v hs ht M).1, eq, sub_self]

/-- A uniform specialization for all positive a, including p².
The exclusion on primes of M holds automatically if p > M+1. -/
theorem mixed_power_iff (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (hd : ¬ (p:ℤ) ∣ P^2+4*C) (hm : ¬ (p:ℤ) ∣ U P C M)
    (ex : ∀ r : ℕ, r.Prime → r ∣ M → ¬ p ∣ r-1 ∧ ¬ p ∣ r+1)
    {a : ℕ} (ha : 0 < a) (k : ℕ) :
    (∃ y : ℕ, (signedPart P C (M*p^a)).natAbs = y^k) ↔
    ∀ r : ℕ, PrimitiveAt P C r (M*p^a) → k ∣ (U P C (M*p^a)).natAbs.factorization r := by
  have pos : 0 < M := Nat.pos_of_ne_zero (fun e => hm (by rw [e, U]; exact dvd_zero _))
  have hn := lt_of_lt_of_le (one_lt_pow₀ hp.one_lt ha.ne') (Nat.le_mul_of_pos_left (p^a) pos)
  have fac : Factors P C (signedPart P C) := signed_factors cp nz
  have cop : (signedPart P C (M*p^a)).natAbs.Coprime (M*p^a) := by
    apply Nat.coprime_of_dvd
    intro r hr hit index
    letI : Fact r.Prime := ⟨hr⟩
    have hpr : ¬ r ∣ p := by
      intro d
      have eq := (hp.dvd_iff_eq hr.ne_one).mp d
      exact avoid_support cp nz hp hd hm hn (eq.symm ▸ hit)
    have dr := (hr.dvd_mul.mp index).resolve_right (mt hr.dvd_of_dvd_pow hpr)
    have no := ex r hr dr
    have dvd : p ∣ M*p^a := dvd_mul_of_dvd_right (dvd_pow_self _ ha.ne') _
    have div := Nat.dvd_ordCompl_of_dvd_not_dvd dvd hpr
    have alt := (order_test fac hn (nz _ (by omega)) cp (Int.natCast_dvd.mpr hit)).2
    exact alt.elim (fun d => no.1 (div.trans d)) (fun d => no.2 (div.trans d))
  have h := removed_power_iff cp nz hn (by decide : 0 < 1) k
  rw [one_mul, remove, (cop.pow_right _).gcd_eq_one, Nat.div_one] at h
  refine h.trans ⟨fun f r pri => f r pri pri.1.not_dvd_one,
    fun f r pri _ => f r pri⟩

#print axioms old_times_power
#print axioms tower_iff
#print axioms mixed_power_iff
end FirstPrimes.CyclotomicValuation
