import CyclicBroad

/-! A cubic divisor-sum cutoff. For the product bound on the odd part,
charge the repeated-prime factor against three powers of the totient.
Only the prime 3 requires an extra constant, and it costs at most 3.

Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.CyclicCubic
open Finset FourierFilter SplitCutoff SplitLucas CyclicExtraction

/-- The factor 3 is attained at p^k = 9. -/
theorem local_bound {p k : ℕ} (hp : p = 3 ∨ 5 ≤ p) (hk : 1 ≤ k) :
    (p^k)^2 * (if 2 ≤ k then 2 else 1)^3 ≤
      (if p=3 then 3 else 1) * (p^(k-1)*(p-1))^3 := by
  by_cases low : k = 1
  · subst k
    simp only [pow_one,show ¬2 ≤ 1 by decide,if_false,one_pow,mul_one,
      Nat.sub_self,pow_zero,one_mul]
    rcases hp with rfl|hp
    · decide
    rw [if_neg (by omega),one_mul]
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [show 5+u-1 = 4+u by omega]
    ring_nf
    omega
  rw [if_pos (by omega : 2 ≤ k),mul_pow (p^(k-1)),← pow_mul,← pow_mul]
  have q : p*2^3 ≤ (if p=3 then 3 else 1)*(p-1)^3 := by
    rcases hp with rfl|hp
    · decide
    rw [if_neg (by omega),one_mul]
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [show 5+u-1 = 4+u by omega]
    ring_nf
    omega
  have hp' : 0 < p := by omega
  calc
    p^(k*2)*2^3 = p^(k*2-1)*(p*2^3) := by
      rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega)]
    _ ≤ p^((k-1)*3)*((if p=3 then 3 else 1)*(p-1)^3) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hp' (by omega)) q
    _ = _ := by rw [mul_left_comm]

theorem odd_size {N : ℕ} (on : Odd N) :
    N^2 * (2^(repeated N).card)^3 ≤ 3*N.totient^3 := by
  have hn := on.pos.ne'
  have fac : (∏ p ∈ N.primeFactors, p ^ N.factorization p) = N :=
    Nat.factorization_prod_pow_eq_self hn
  have corners : (2 : ℕ) ^ (repeated N).card =
      ∏ p ∈ N.primeFactors, if p^2 ∣ N then 2 else 1 := by
    rw [← prod_filter,prod_const]
    rfl
  have extra : (∏ p ∈ N.primeFactors, if p = 3 then 3 else 1) ≤ (3 : ℕ) := by
    by_cases h : 3 ∈ N.primeFactors
    · rw [prod_eq_single_of_mem 3 h]
      · decide
      · intro p _ ne; exact if_neg ne
    · rw [prod_eq_one (fun p hp => if_neg (show p ≠ 3 from fun e => h (e ▸ hp)))]
      decide
  apply le_trans _ (Nat.mul_le_mul_right (N.totient^3) extra)
  rw [corners,Nat.totient_eq_prod_factorization hn,Nat.prod_factorization_eq_prod_primeFactors,
    ← prod_pow,← prod_pow]
  nth_rw 1 [← fac]
  rw [← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod'
  intro p hp
  obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hp
  have ne : p ≠ 2 := fun eq => on.not_two_dvd_nat (eq ▸ dvd)
  have po := Nat.odd_iff.mp (pr.odd_of_ne_two ne)
  have lo : p = 3 ∨ 5 ≤ p := by have := pr.two_le; omega
  have one : 1 ≤ N.factorization p :=
    (pr.pow_dvd_iff_le_factorization hn).mp (by simpa only [pow_one] using dvd)
  simp only [pr.pow_dvd_iff_le_factorization hn]
  exact local_bound lo one

theorem size_of_degree {N C : ℕ} (on : Odd N)
    (deg : N.totient ≤ C * 2 ^ (repeated N).card) :
    N^2 ≤ 3*C^3 := by
  have h := (odd_size on).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left deg 3))
  rw [mul_pow C,← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

variable {K : Type*} [Field K] [CharP K 2]
    {N M a D D₀ : ℕ} {double delta : Bool} [NeZero N]

theorem excludes (on : Odd N) (pos : 0 < D₀)
    (large : 12*D₀*(8*∑ d ∈ D₀.divisors, d)^3 ≤ 2^a*N) :
    ¬Tests K a N D₀ := by
  rintro ⟨D,M,b,t,d,cp,hz,om,ml,ms,dy,od,sf,first,second⟩
  apply large.not_gt
  by_cases hn : 1 < N
  · have degree : N.totient ≤ 8*2^(repeated N).card * ∑ j ∈ D.divisors, j := by
      have raw := first hn
      rw [ml hn] at raw hz
      exact first_bound on hn od.pos cp (RawDescent.to_test hz hn on od sf cp raw)
    rw [mul_right_comm] at degree
    have bound := size_of_degree on degree
    have up : (∑ j ∈ D.divisors, j) ≤ ∑ j ∈ D₀.divisors, j :=
      sum_le_sum_of_subset (Nat.divisors_subset_of_dvd pos.ne' d)
    have lo : N^2 ≤ 3*(8*∑ j ∈ D₀.divisors,j)^3 :=
      bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 up) 3))
    have div : N ∣ M := by rw [ml hn]; exact dvd_mul_right _ _
    have upper : M ≤ N*D₀ := by rw [ml hn]; exact Nat.mul_le_mul_left _ (Nat.le_of_dvd pos d)
    have lim : 2^a < 4*N*D₀ := by
      refine LargeTwo.large hz om div upper rfl dy ?_ hn
      intro h _
      simpa only [TwoTest,if_neg hn.ne'] using second h
    calc
      _ < 4*N*D₀*N := Nat.mul_lt_mul_of_pos_right lim on.pos
      _ = 4*D₀*N^2 := by ring
      _ ≤ 4*D₀*(3*(8*∑ j ∈ D₀.divisors,j)^3) := Nat.mul_le_mul_left _ lo
      _ = _ := by ring
  · have eq : N = 1 := by have := on.pos; omega
    have lim : 2^a < 36*D₀ := by
      refine LargeTwo.small hz om (ms eq).1 (ms eq).2 rfl dy ?_ eq
      intro h _
      simpa only [TwoTest,if_pos eq] using second h
    have one : 1 ≤ ∑ j ∈ D₀.divisors, j :=
      single_le_sum (f:=fun j : ℕ => j) (fun _ _ => Nat.zero_le _)
        (Nat.one_mem_divisors.mpr pos.ne')
    rw [eq,mul_one]
    calc
      _ < 36*D₀ := lim
      _ = 12*D₀*3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((show 3 ≤ 8^3 by decide).trans
        (Nat.pow_le_pow_left (by omega) 3))

theorem impossible (on : Odd N) (pos : 0 < D₀) (d : D ∣ D₀) (cp : N.Coprime D)
    (od : Odd D) (sf : Squarefree D) (om : Odd M) (hm : 1 < M)
    (ml : 1 < N → M = N*D) (ms : N = 1 → 3 ∣ M ∧ M ≤ 3*D₀)
    (large : 12*D₀*(8*∑ d ∈ D₀.divisors, d)^3 ≤ 2^a*N)
    (root : ∃ t : K, IsPrimitiveRoot t M) : ¬Data K M N a double delta :=
  fun h => excludes on pos large (CyclicBroad.tests on d cp od sf om hm ml ms root h)

#print axioms local_bound
#print axioms odd_size
#print axioms size_of_degree
#print axioms excludes
#print axioms impossible
end FirstPrimes.CyclicCubic
