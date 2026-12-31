import EscapeMass

/-! Radical and parity estimates for every multiple of the Lucas factor.

At a failure, every non-index prime dividing the factor A has even
valuation in A. Thus the product κ(A) of its odd-valuation primes
divides n. For B = A L, the proofs below give
  rad(B)^2 ∣ κ(A) B L     and     κ(B) ∣ κ(A) κ(L).
No coprimality of A and L is required. The numerical radical inequality
requires L > 0. The divisibility statement also holds for L = 0.

Rebuild from the sieve directory using ./verify_filtered_mass.sh.
Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.FilteredMass
open FirstPrimes.Lucas FirstPrimes.CycloOrder FirstPrimes.CyclotomicValuation
open FirstPrimes.EscapeMass Finset

variable {u v p n A B L : ℕ} {P C : ℤ}

noncomputable def ker (u : ℕ) : ℕ :=
  ∏ p ∈ u.primeFactors, p ^ (u.factorization p % 2)

theorem ker_pos (u : ℕ) : 0 < ker u :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem ker_val (hu : u ≠ 0) (p : ℕ) :
    (ker u).factorization p = u.factorization p % 2 := by
  by_cases hp : p.Prime
  · unfold ker
    rw [Nat.factorization_prod_apply (fun _ hi =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hi).ne_zero)]
    by_cases hd : p ∣ u
    · rw [sum_eq_single_of_mem p (Nat.mem_primeFactors.mpr ⟨hp,hd,hu⟩),
        Nat.factorization_pow_self hp]
      intro q hq ne
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow,Finsupp.single_eq_of_ne ne.symm]
    · rw [Nat.factorization_eq_zero_of_not_dvd hd,sum_eq_zero]
      · rfl
      intro q hq
      have ne : p ≠ q := by rintro rfl; exact hd (Nat.mem_primeFactors.mp hq).2.1
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow,Finsupp.single_eq_of_ne ne]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]

theorem ker_dvd_iff (hu : u ≠ 0) (hp : p.Prime) :
    p ∣ ker u ↔ Odd (u.factorization p) := by
  rw [Nat.odd_iff,← ker_val hu p]
  have h := ker_val hu p
  constructor
  · intro hd
    have := hp.factorization_pos_of_dvd (ker_pos u).ne' hd
    omega
  · exact fun he => Nat.dvd_of_factorization_pos (by omega)

theorem ker_squarefree (hu : u ≠ 0) : Squarefree (ker u) := by
  apply (Nat.squarefree_iff_factorization_le_one (ker_pos u).ne').mpr
  intro p
  rw [ker_val hu]
  omega

theorem ker_mul_dvd (hu : u ≠ 0) (hv : v ≠ 0) : ker (u*v) ∣ ker u * ker v := by
  apply (Nat.factorization_le_iff_dvd (ker_pos _).ne'
    (mul_ne_zero (ker_pos u).ne' (ker_pos v).ne')).mp
  intro p
  rw [ker_val (mul_ne_zero hu hv),Nat.factorization_mul hu hv,Finsupp.add_apply,
      Nat.factorization_mul (ker_pos u).ne' (ker_pos v).ne',Finsupp.add_apply,
      ker_val hu,ker_val hv]
  omega

/-- The loss depends on the odd valuations of A, even if L contains
additional copies of the same primes. -/
theorem rad_mul_dvd (ha : A ≠ 0) (eq : B = A*L) : rad B ^ 2 ∣ ker A * B * L := by
  by_cases hb : B = 0
  · rw [hb,mul_zero,zero_mul]
    exact dvd_zero _
  have hd : A ∣ B := ⟨L,eq⟩
  have h : rad B ^ 2 * A ∣ ker A * B ^ 2 := by
    apply mass_dvd hb (ker_pos A).ne' hd
    intro p hp hpA
    by_cases h2 : p^2 ∣ A
    · exact Or.inr (h2.trans hd)
    · have h1 := hp.factorization_pos_of_dvd ha hpA
      rw [hp.pow_dvd_iff_le_factorization ha] at h2
      exact Or.inl ((ker_dvd_iff ha hp).mpr (Nat.odd_iff.mpr (by omega)))
  apply (Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero ha)).mp
  rwa [show ker A*B*L*A = ker A*B^2 by rw [eq]; ring]

noncomputable def factor (P C : ℤ) (n : ℕ) := (signedPart P C n).natAbs

theorem factor_ne (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) : factor P C n ≠ 0 := by
  apply Int.natAbs_ne_zero.mpr
  have hu := nz n (by omega)
  rw [factor_split (signed_factors cp nz) hn] at hu
  exact (mul_ne_zero_iff.mp hu).1

theorem odd_prime (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) (bad : ¬ ∃ q, OddAt P C q n)
    (hp : p.Prime) (hd : p ∣ ker (factor P C n)) :
    p ∣ n ∧ (p:ℤ) ∣ signedPart P C n := by
  haveI : Fact p.Prime := ⟨hp⟩
  have ho := (ker_dvd_iff (factor_ne cp nz hn) hp).mp hd
  have hit : (p:ℤ) ∣ signedPart P C n := by
    apply Int.natCast_dvd.mpr
    apply Nat.dvd_of_factorization_pos
    change (factor P C n).factorization p ≠ 0
    rw [Nat.odd_iff] at ho
    omega
  refine ⟨?_,hit⟩
  by_contra good
  have fac : Factors P C (signedPart P C) := signed_factors cp nz
  have hu := nz n (by omega)
  obtain ⟨disc,rk⟩ := primitive fac hn hu cp hit good
  apply bad
  refine ⟨p,⟨hp,disc,(rk n).mpr dvd_rfl,fun i hi lt d =>
    lt.not_ge (Nat.le_of_dvd hi ((rk i).mp d))⟩,?_⟩
  rw [LucasTarget.exact_odd hp hu,multiplicity fac hn hu cp hit good]
  exact ho

theorem kernel_dvd_index (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) (bad : ¬ ∃ q, OddAt P C q n) :
    ker (factor P C n) ∣ n := by
  rw [← Nat.prod_primeFactors_of_squarefree (ker_squarefree (factor_ne cp nz hn))]
  refine dvd_trans (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) ?_)
    (Nat.prod_primeFactors_dvd n)
  intro p hp
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨pr,(odd_prime cp nz hn bad pr hd).1,by omega⟩

theorem filtered_dvd (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) (bad : ¬ ∃ q, OddAt P C q n) (eq : B = factor P C n * L) :
    rad B ^ 2 ∣ n * B * L :=
  (rad_mul_dvd (factor_ne cp nz hn) eq).trans
    (mul_dvd_mul_right (mul_dvd_mul_right (kernel_dvd_index cp nz hn bad) B) L)

theorem filtered_le (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) (bad : ¬ ∃ q, OddAt P C q n)
    (eq : B = factor P C n * L) (hl : 0 < L) : rad B ^ 2 ≤ n * B * L :=
  Nat.le_of_dvd (mul_pos (mul_pos (by omega)
    (eq.symm ▸ mul_pos (Nat.pos_of_ne_zero (factor_ne cp nz hn)) hl)) hl)
    (filtered_dvd cp nz hn bad eq)

theorem filtered_kernel (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) (bad : ¬ ∃ q, OddAt P C q n)
    (eq : B = factor P C n * L) (hl : L ≠ 0) : ker B ∣ n * ker L := by
  rw [eq]
  exact (ker_mul_dvd (factor_ne cp nz hn) hl).trans
    (mul_dvd_mul_right (kernel_dvd_index cp nz hn bad) _)

/-- The only possible competing index primes are 2 and 3. Their
simultaneous order tests force n to divide 12. -/
theorem no_pair (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (big : 12 < n) {q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (hqn : q ∣ n) (hitp : (p:ℤ) ∣ signedPart P C n)
    (hitq : (q:ℤ) ∣ signedPart P C n) : False := by
  have fac : Factors P C (signedPart P C) := signed_factors cp nz
  have hu := nz n (by omega)
  have hn : 1 < n := by omega
  haveI : Fact p.Prime := ⟨hp⟩
  have p2 := hp.two_le
  have odd := hq.eq_two_or_odd.resolve_left (by omega)
  have eq : p = 2 := hp.eq_two_or_odd.resolve_right (fun hodd =>
    lt.not_ge (largest fac hn hu cp hitp hodd hq odd hqn))
  subst p
  have eq : q = 3 := by
    by_contra ne
    apply avoid_two fac hn hu cp hqn (by omega) (by omega)
    simpa using hitp
  subst q
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have two : n / 2^n.factorization 2 ∣ 12 := by
    rcases (order_test (p:=2) fac hn hu cp hitp).2 with h|h <;> exact h.trans (by decide)
  have three : n / 3^n.factorization 3 ∣ 12 := by
    rcases (order_test (p:=3) fac hn hu cp hitq).2 with h|h <;> exact h.trans (by decide)
  have h₂ : n ∣ 12 * 2^n.factorization 2 := by
    have h := mul_dvd_mul_left (2^n.factorization 2) two
    rwa [Nat.ordProj_mul_ordCompl_eq_self,mul_comm] at h
  have h₃ : n ∣ 12 * 3^n.factorization 3 := by
    have h := mul_dvd_mul_left (3^n.factorization 3) three
    rwa [Nat.ordProj_mul_ordCompl_eq_self,mul_comm] at h
  have hg := Nat.dvd_gcd h₂ h₃
  have rel : Nat.Coprime 2 3 := by decide
  rw [Nat.gcd_mul_left,(rel.pow _ _).gcd_eq_one,mul_one] at hg
  exact big.not_ge (Nat.le_of_dvd (by decide) hg)

/-- The parity kernel is the exact square class. -/
theorem square_class (hu : u ≠ 0) : ∃ y : ℕ, u = ker u * y^2 := by
  refine ⟨∏ p ∈ u.primeFactors, p ^ (u.factorization p / 2),?_⟩
  unfold ker
  rw [← prod_pow,← prod_mul_distrib]
  apply Eq.trans (Nat.factorization_prod_pow_eq_self hu).symm
  apply prod_congr rfl
  intro p _
  rw [← pow_mul,← pow_add]
  congr 1
  omega

/-- For n > 12 the odd-valuation kernel is 1 or a single index prime. -/
theorem kernel_shape (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (big : 12 < n) (bad : ¬ ∃ q, OddAt P C q n) :
    ker (factor P C n) = 1 ∨ (ker (factor P C n)).Prime ∧ ker (factor P C n) ∣ n := by
  have hn : 1 < n := by omega
  by_cases one : ker (factor P C n) = 1
  · exact Or.inl one
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd one
  obtain ⟨pn,hitp⟩ := odd_prime cp nz hn bad hp hd
  have eq : (ker (factor P C n)).primeFactors = {p} := by
    ext q
    rw [Finset.mem_singleton]
    constructor
    · intro hq
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hq
      obtain ⟨qn,hitq⟩ := odd_prime cp nz hn bad pr dv
      exact le_antisymm
        (le_of_not_gt (fun lt => no_pair cp nz big hp pr lt qn hitp hitq))
        (le_of_not_gt (fun lt => no_pair cp nz big pr hp lt pn hitq hitp))
    · rintro rfl
      exact Nat.mem_primeFactors.mpr ⟨hp,hd,(ker_pos _).ne'⟩
  right
  rw [← Nat.prod_primeFactors_of_squarefree (ker_squarefree (factor_ne cp nz hn)),
    eq,prod_singleton]
  exact ⟨hp,pn⟩

/-- Any upper bound on the prime factors of n, in particular the largest
prime, suffices for both numerical estimates. Divisibility still uses
the actual kernel. The order argument does not rule out 2 when the
largest prime is odd. -/
theorem filtered_largest (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (big : 12 < n) (bad : ¬ ∃ q, OddAt P C q n)
    (eq : B = factor P C n * L) (hl : 0 < L)
    {q : ℕ} (maxp : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ q) :
    rad B^2 ≤ q * B * L ∧ ker B ≤ q * ker L := by
  have ha := factor_ne cp nz (by omega : 1 < n)
  have hb : 0 < B := eq.symm ▸ mul_pos (Nat.pos_of_ne_zero ha) hl
  have small : ker (factor P C n) ≤ q := by
    rcases kernel_shape cp nz big bad with one|⟨pr,dv⟩
    · obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      rw [one]
      exact pr.one_lt.le.trans (maxp p pr dv)
    · exact maxp _ pr dv
  constructor
  · exact (Nat.le_of_dvd (mul_pos (mul_pos (ker_pos _) hb) hl) (rad_mul_dvd ha eq)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small))
  · rw [eq]
    exact (Nat.le_of_dvd (mul_pos (ker_pos _) (ker_pos _)) (ker_mul_dvd ha hl.ne')).trans
      (Nat.mul_le_mul_right _ small)

/-- In particular, above 12 every failure gives a square or a square
times a single index prime, with either discriminant sign. -/
theorem square_or_prime (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (big : 12 < n) (bad : ¬ ∃ q, OddAt P C q n) :
    ∃ y : ℕ, factor P C n = y^2 ∨
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ factor P C n = p * y^2 := by
  obtain ⟨y,eq⟩ := square_class (factor_ne cp nz (by omega : 1 < n))
  refine ⟨y,?_⟩
  rcases kernel_shape cp nz big bad with one|⟨pr,dv⟩
  · exact Or.inl (by rwa [one,one_mul] at eq)
  · exact Or.inr ⟨_,pr,dv,eq⟩

#print axioms square_or_prime
#print axioms ker_val
#print axioms ker_mul_dvd
#print axioms rad_mul_dvd
#print axioms odd_prime
#print axioms kernel_dvd_index
#print axioms filtered_dvd
#print axioms filtered_le
#print axioms filtered_kernel
#print axioms no_pair
#print axioms kernel_shape
#print axioms filtered_largest
end FirstPrimes.FilteredMass
