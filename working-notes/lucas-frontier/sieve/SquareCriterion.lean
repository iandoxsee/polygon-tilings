import SampleComplete

/-! A square test with no correction factor for 4 | Q and real roots.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SplitReturn
open FirstPrimes.Lucas FirstPrimes.CycloOrder FirstPrimes.CyclotomicValuation
open FirstPrimes.SplitLucas FirstPrimes.TargetEquivalence

variable {P Q : ℤ} {n : ℕ}

/-- This direction only uses first occurrence and nonvanishing. -/
theorem witness_nonsquare (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hn : 1 < n) (w : Witness P Q n) :
    ¬ ∃ y : ℕ, (signedPart P (-Q) n).natAbs = y^2 := by
  obtain ⟨p,prime,_,rank,odd⟩ := w
  haveI : Fact p.Prime := ⟨prime⟩
  have nz := nonzero hp hd
  let A := signedPart P (-Q)
  have fac : Factors P (-Q) A :=
    signed_factors (Int.isCoprime_iff_gcd_eq_one.mpr co).neg_right nz
  let t := (n.divisors.erase 1).erase n
  have ht : ¬(p:ℤ) ∣ ∏ i ∈ t, A i := by
    let F := ZMod p
    rw [← CharP.intCast_eq_zero_iff F p, Int.cast_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi hz
    obtain ⟨hi0,hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨hi1,hi⟩ := Finset.mem_erase.mp hi
    have hid := (Nat.mem_divisors.mp hi).1
    have pos := Nat.pos_of_dvd_of_pos hid (by omega : 0 < n)
    have hpi := (CharP.intCast_eq_zero_iff F p _).mp hz
    apply hi0
    apply Nat.dvd_antisymm hid
    apply (rank i).mp
    rw [minus, ← Int.natCast_dvd, factor_split fac (by omega : 1 < i)]
    exact dvd_mul_of_dvd_left hpi _
  have ne := nz n (by omega)
  rw [factor_split fac hn] at ne
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp ne
  rw [Int.natCast_dvd] at ht
  rw [minus, factor_split fac hn, Int.natAbs_mul, Nat.factorization_mul
    (Int.natAbs_ne_zero.mpr a) (Int.natAbs_ne_zero.mpr b), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd ht, add_zero] at odd
  rintro ⟨y,hy⟩
  change Odd ((signedPart P (-Q) n).natAbs.factorization p) at odd
  rw [hy, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.odd_iff] at odd
  omega

theorem criterion (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) :
    Witness P Q n ↔ ¬ ∃ y : ℕ, (signedPart P (-Q) n).natAbs = y^2 := by
  refine ⟨witness_nonsquare co hp hd (by omega),fun ns => ?_⟩
  by_contra h
  exact ns (failure_square_complete co hp hd hq hn h)
end FirstPrimes.SplitReturn
#print axioms FirstPrimes.SplitReturn.criterion
