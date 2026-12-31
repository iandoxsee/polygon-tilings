import FilteredMass

/-! Exact parity tests for a signed Lucas factor and any filter
obtained by adjoining factors supported on strictly earlier terms.

The recurrence uses C = -Q. A witness is a prime with odd valuation,
possibly the prime 2, occurring first at n and outside P²+4C.
Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.ExactWitness
open FirstPrimes.Lucas FirstPrimes.CycloOrder FirstPrimes.CyclotomicValuation
open FirstPrimes.FilteredMass FirstPrimes.LucasTarget FirstPrimes.TargetFactors
open Finset

variable {u n p B L : ℕ} {P C : ℤ}

/-- Keep exactly the primes of odd multiplicity outside n. -/
noncomputable def clean (u n : ℕ) := ker (remove u n)

theorem clean_pos (u n : ℕ) : 0 < clean u n := ker_pos _

theorem positive_remove (hu : 0 < u) (n : ℕ) : 0 < remove u n :=
  Nat.div_pos (Nat.gcd_le_left _ hu) (Nat.gcd_pos_of_pos_left _ hu)

theorem clean_val (hu : 0 < u) (hn : 0 < n) (hp : p.Prime) :
    (clean u n).factorization p = if p ∣ n then 0 else u.factorization p % 2 := by
  rw [clean,ker_val (positive_remove hu n).ne',remove_valuation hu hn hp]
  split <;> rfl

/-- Stripping all powers before taking the parity kernel is equivalent
to taking the kernel first, followed by just one gcd. -/
theorem clean_gcd (hu : 0 < u) (hn : 0 < n) :
    clean u n = ker u / (ker u).gcd n := by
  have h := ker_pos u
  apply Nat.eq_of_factorization_eq (clean_pos _ _).ne'
    (Nat.div_pos (Nat.gcd_le_left n h) (Nat.gcd_pos_of_pos_left n h)).ne'
  intro p
  by_cases hp : p.Prime
  · rw [clean_val hu hn hp,Nat.factorization_div (Nat.gcd_dvd_left _ _),
        Nat.factorization_gcd h.ne' hn.ne', Finsupp.tsub_apply,Finsupp.inf_apply,
        ker_val hu.ne']
    split
    next hd =>
      have hv := hp.factorization_pos_of_dvd hn.ne' hd
      rw [inf_eq_left.mpr (by omega)]
      omega
    next hd =>
      rw [Nat.factorization_eq_zero_of_not_dvd hd]
      simp
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
        Nat.factorization_eq_zero_of_not_prime _ hp]

noncomputable def J (P C : ℤ) (n : ℕ) := clean (factor P C n) n

open scoped Classical in
noncomputable def witnesses (P C : ℤ) (n : ℕ) :=
  (U P C n).natAbs.primeFactors.filter (fun p => OddAt P C p n)

/-- Any non-index prime of the nth factor is primitive. In particular
an index prime dividing the discriminant is never retained. -/
theorem primitive_factor (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) (hp : p.Prime) (free : ¬ p ∣ n) (d : p ∣ factor P C n) :
    PrimitiveAt P C p n := by
  letI : Fact p.Prime := ⟨hp⟩
  have hit : (p:ℤ) ∣ signedPart P C n := Int.natCast_dvd.mpr d
  obtain ⟨disc,rk⟩ := primitive (signed_factors cp nz) hn (nz n (by omega)) cp hit free
  exact ⟨hp,disc,(rk n).mpr dvd_rfl,fun i hi lt e =>
    lt.not_ge (Nat.le_of_dvd hi ((rk i).mp e))⟩

/-- Last-factor test, with no parity or sign restrictions on P and C. -/
theorem witness_iff (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) :
    OddAt P C p n ↔ p.Prime ∧ ¬ p ∣ n ∧ Odd ((factor P C n).factorization p) := by
  have fac : Factors P C (signedPart P C) := signed_factors cp nz
  have hu := nz n (by omega)
  constructor
  · rintro ⟨prim,odd⟩
    haveI : Fact p.Prime := ⟨prim.1⟩
    have free := index_free (by omega) prim
    refine ⟨prim.1,free,?_⟩
    rw [factor,← multiplicity fac hn hu cp (hits_last fac hn prim) free]
    exact (exact_odd prim.1 hu).mp odd
  · rintro ⟨hp,free,odd⟩
    haveI : Fact p.Prime := ⟨hp⟩
    have d : p ∣ factor P C n :=
      Nat.dvd_of_factorization_pos (by rw [Nat.odd_iff] at odd;omega)
    refine ⟨primitive_factor cp nz hn hp free d,(exact_odd hp hu).mpr ?_⟩
    rw [multiplicity fac hn hu cp (Int.natCast_dvd.mpr d) free]
    exact odd

theorem mem_J (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) : p ∈ (J P C n).primeFactors ↔ OddAt P C p n := by
  have hf := Nat.pos_of_ne_zero (factor_ne cp nz hn)
  rw [J,clean,Nat.mem_primeFactors,witness_iff cp nz hn]
  apply and_congr_right
  intro hp
  rw [ker_dvd_iff (positive_remove hf n).ne' hp,remove_valuation hf (by omega) hp]
  by_cases h : p ∣ n <;> simp [h,(ker_pos _).ne']

theorem product_witnesses (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) : J P C n = ∏ p ∈ witnesses P C n, p := by
  classical
  have sf : Squarefree (J P C n) :=
    ker_squarefree (positive_remove (Nat.pos_of_ne_zero (factor_ne cp nz hn)) n).ne'
  have hs : witnesses P C n = (J P C n).primeFactors := by
    ext p
    rw [witnesses,mem_filter,mem_J cp nz hn]
    exact and_iff_right_of_imp (fun h => Nat.mem_primeFactors.mpr
      ⟨h.1.1,Int.natCast_dvd.mp h.1.2.2.1,Int.natAbs_ne_zero.mpr (nz n (by omega))⟩)
  rw [hs,Nat.prod_primeFactors_of_squarefree sf]

theorem failure_square (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) :
    (¬ ∃ p, OddAt P C p n) ↔ IsSquare (remove (factor P C n) n) := by
  have h := remove_test (Nat.pos_of_ne_zero (factor_ne cp nz hn)) (by omega : 0 < n)
  rw [← not_iff_not]
  simpa only [not_not] using
    ((exists_congr (fun _ => witness_iff cp nz hn)).trans h.symm)

theorem failure_one (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) : (¬ ∃ p, OddAt P C p n) ↔ J P C n = 1 := by
  constructor
  · intro bad
    have hd := kernel_dvd_index cp nz hn bad
    rw [J,clean_gcd (Nat.pos_of_ne_zero (factor_ne cp nz hn)) (by omega),
      Nat.gcd_eq_left hd,Nat.div_self (ker_pos _)]
  · rintro h ⟨p,hp⟩
    have d := (Nat.mem_primeFactors.mp ((mem_J cp nz hn).mpr hp)).2.1
    rw [h] at d
    exact hp.1.1.not_dvd_one d

/-- At any step A ∣ B ∣ |U_n| in the divisor lattice, the two factors
A and B/A cannot share a non-index prime. Indeed A already has its
full valuation in |U_n|. -/
theorem disjoint (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) (eq : B = factor P C n * L) (sub : B ∣ (U P C n).natAbs)
    (hp : p.Prime) (free : ¬ p ∣ n) (hit : p ∣ factor P C n) : ¬ p ∣ L := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hu := nz n (by omega)
  have hU := Int.natAbs_ne_zero.mpr hu
  have hB := ne_zero_of_dvd_ne_zero hU sub
  have hL := (mul_ne_zero_iff.mp (eq ▸ hB : factor P C n * L ≠ 0)).2
  have le := (Nat.factorization_le_iff_dvd hB hU).mpr sub p
  have same : (U P C n).natAbs.factorization p = (factor P C n).factorization p :=
    multiplicity (signed_factors cp nz) hn hu cp (Int.natCast_dvd.mpr hit) free
  rw [eq,Nat.factorization_mul (factor_ne cp nz hn) hL,Finsupp.add_apply,same] at le
  intro h
  have := hp.factorization_pos_of_dvd hL h
  omega

/-- Exact factorization for any intermediate divisor, with index
primes removed on both sides. -/
theorem ratio (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) (eq : B = factor P C n * L) (sub : B ∣ (U P C n).natAbs) :
    clean B n = J P C n * clean L n := by
  have hB := ne_zero_of_dvd_ne_zero (Int.natAbs_ne_zero.mpr (nz n (by omega))) sub
  have hL := (mul_ne_zero_iff.mp (eq ▸ hB : factor P C n * L ≠ 0)).2
  have ha := factor_ne cp nz hn
  have hn0 : 0 < n := by omega
  unfold J
  apply Nat.eq_of_factorization_eq (clean_pos _ _).ne'
    (mul_ne_zero (clean_pos _ _).ne' (clean_pos _ _).ne')
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (clean_pos _ _).ne' (clean_pos _ _).ne',Finsupp.add_apply,
      clean_val (Nat.pos_of_ne_zero hB) hn0 hp,clean_val (Nat.pos_of_ne_zero ha) hn0 hp,
      clean_val (Nat.pos_of_ne_zero hL) hn0 hp,eq,Nat.factorization_mul ha hL,Finsupp.add_apply]
    by_cases free : p ∣ n
    · simp [free]
    by_cases hit : p ∣ factor P C n
    · simp [free,Nat.factorization_eq_zero_of_not_dvd (disjoint cp nz hn eq sub hp free hit)]
    · simp [free,Nat.factorization_eq_zero_of_not_dvd hit]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
        Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Direct recovery from B by a single gcd, without computing κ(L). -/
theorem recover (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) (eq : B = factor P C n * L) (sub : B ∣ (U P C n).natAbs) :
    ker B / (ker B).gcd (n*L) = J P C n := by
  have hB := ne_zero_of_dvd_ne_zero (Int.natAbs_ne_zero.mpr (nz n (by omega))) sub
  have hL := (mul_ne_zero_iff.mp (eq ▸ hB : factor P C n * L ≠ 0)).2
  have ha := factor_ne cp nz hn
  have hn0 : 0 < n := by omega
  have h := mul_pos hn0 (Nat.pos_of_ne_zero hL)
  rw [← clean_gcd (Nat.pos_of_ne_zero hB) h,J]
  apply Nat.eq_of_factorization_eq (clean_pos _ _).ne' (clean_pos _ _).ne'
  intro p
  by_cases hp : p.Prime
  · rw [clean_val (Nat.pos_of_ne_zero hB) h hp,clean_val (Nat.pos_of_ne_zero ha) hn0 hp,
        eq,Nat.factorization_mul ha hL,Finsupp.add_apply]
    simp only [hp.dvd_mul]
    by_cases free : p ∣ n
    · simp [free]
    by_cases hit : p ∣ L
    · have no : ¬ p ∣ factor P C n := fun hd => disjoint cp nz hn eq sub hp free hd hit
      simp [free,hit,Nat.factorization_eq_zero_of_not_dvd no]
    · simp [free,hit,Nat.factorization_eq_zero_of_not_dvd hit]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
        Nat.factorization_eq_zero_of_not_prime _ hp]

/-- No witness equals a prime index, even for a ramified first hit.
For example, U₅=5 in the Fibonacci recurrence with discriminant 5. -/
theorem prime_index (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (prime : n.Prime) : ¬ n ∣ J P C n := by
  intro hn
  have hit := (mem_J cp nz prime.one_lt).mp
    (Nat.mem_primeFactors.mpr ⟨prime,hn,(clean_pos _ _).ne'⟩)
  exact index_free prime.pos hit.1 dvd_rfl

/-- For n odd and greater than three, a witness is odd and the two
residue classes sharpen from ±1 modulo n to ±1 modulo 2n. -/
def step (n : ℕ) := if 3 < n ∧ Odd n then 2*n-1 else n-1

theorem step_le (hn : 1 < n) (hit : OddAt P C p n) : step n ≤ p := by
  have pp := hit.1.1.one_lt
  have h := bound (by omega) hit.1
  have lo : n-1 ≤ p := by
    rcases h with h | h
    · have := Nat.le_of_dvd (by omega : 0 < p-1) h
      omega
    · have := Nat.le_of_dvd (by omega : 0 < p+1) h
      omega
  unfold step
  split
  next big =>
    have cp := Nat.coprime_two_left.mpr big.2
    have odd := hit.1.1.eq_two_or_odd.resolve_left (by omega)
    rcases h with h|h
    · have := Nat.le_of_dvd (by omega : 0 < p-1)
        (cp.mul_dvd_of_dvd_of_dvd (by omega) h)
      omega
    · have := Nat.le_of_dvd (by omega : 0 < p+1)
        (cp.mul_dvd_of_dvd_of_dvd (by omega) h)
      omega
  next => exact lo

theorem count_bound (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) : step n ^ (witnesses P C n).card ≤ J P C n := by
  classical
  rw [product_witnesses cp nz hn,← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ hp =>
    step_le hn (Finset.mem_filter.mp hp).2)

/-- No intermediate values are possible. The statement includes n = 2
and n = 3 where the numerical lower bounds alone are insufficient to
distinguish failure from success. -/
theorem gap (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) (hit : ∃ p, OddAt P C p n) : max 2 (step n) ≤ J P C n := by
  obtain ⟨p,hp⟩ := hit
  have hd := (Nat.mem_primeFactors.mp ((mem_J cp nz hn).mpr hp)).2.1
  exact (max_le hp.1.1.two_le (step_le hn hp)).trans (Nat.le_of_dvd (clean_pos _ _) hd)

/-- Thus every intermediate divisor gives an exact two-sided numerical
test after removal. No restrictions on the prime support of n. -/
theorem filtered_iff (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) (eq : B = factor P C n * L) (sub : B ∣ (U P C n).natAbs) :
    (∃ p, OddAt P C p n) ↔ max 2 (step n) * clean L n ≤ clean B n := by
  rw [ratio cp nz hn eq sub]
  constructor
  · exact fun h => Nat.mul_le_mul_right _ (gap cp nz hn h)
  · intro le
    by_contra bad
    rw [(failure_one cp nz hn).mp bad,one_mul] at le
    have gt := lt_mul_of_one_lt_left (clean_pos L n)
      (show 1 < max 2 (step n) from (by omega))
    exact gt.not_ge le

#print axioms clean_gcd
#print axioms witness_iff
#print axioms product_witnesses
#print axioms failure_square
#print axioms failure_one
#print axioms ratio
#print axioms recover
#print axioms prime_index
#print axioms count_bound
#print axioms gap
#print axioms filtered_iff

end FirstPrimes.ExactWitness
