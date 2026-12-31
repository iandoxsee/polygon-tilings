import CyclicCubic

/-! A family of explicit cutoff inequalities. An integer r ≥ 2 trades
a larger absolute constant for a lower exponent 2 + 2/r of the divisor sum.
Only the local exponents 1 and 2 enter the constant. Every higher prime
power improves the inequality.

Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.CyclicPowers
open Finset FourierFilter SplitCutoff SplitLucas CyclicExtraction

def ceiling (x d : ℕ) := (x-1)/d + 1

theorem ceiling_spec (x : ℕ) {d : ℕ} (hd : 0 < d) : x ≤ ceiling x d * d := by
  have h := Nat.mod_add_div (x-1) d
  have low := Nat.mod_lt (x-1) hd
  rw [ceiling,add_mul,one_mul,mul_comm _ d]
  omega

def cost (r p : ℕ) :=
  max (ceiling (p^r) ((p-1)^(r+1)))
    (ceiling ((p^2)^r * 2^(r+1)) ((p*(p-1))^(r+1)))

def small (r : ℕ) : Finset ℕ :=
  (range (2^(r+1)+1)).filter (fun p => Nat.Prime p ∧ 3 ≤ p)

def factor (r : ℕ) := ∏ p ∈ small r, cost r p

theorem positive (r p : ℕ) : 0 < cost r p :=
  lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)

theorem unit_cost {r p : ℕ} (hp : 2^(r+1) < p) : cost r p = 1 := by
  have a : 2^r ≤ 2^(r+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have l : 1 < p := by have : 0 < 2^r := by positivity
                       omega
  have lo : p^r ≤ (p-1)^(r+1) := by
    calc
      _ ≤ (2*(p-1))^r := Nat.pow_le_pow_left (by omega) _
      _ = 2^r * (p-1)^r := mul_pow _ _ _
      _ ≤ (p-1)*(p-1)^r := Nat.mul_le_mul_right _ (by omega)
      _ = _ := (pow_succ' _ _).symm
  have hi : (p^2)^r * 2^(r+1) ≤ (p*(p-1))^(r+1) := by
    rw [pow_two,mul_pow,mul_pow,mul_right_comm,pow_succ p]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hp.le) lo
  have one {x d : ℕ} (h : x ≤ d) (hd : 0 < d) : ceiling x d = 1 :=
    by rw [ceiling,Nat.div_eq_of_lt (by omega)]
  have pos : 0 < p-1 := by omega
  rw [cost,one lo (by positivity),one hi (by positivity),max_self]

theorem local_bound {p k : ℕ} (r : ℕ) (hp : 3 ≤ p) (hk : 1 ≤ k) :
    (p^k)^r * (if 2 ≤ k then 2 else 1)^(r+1) ≤
      cost r p * (p^(k-1)*(p-1))^(r+1) := by
  have pos : 0 < p-1 := by omega
  by_cases h : k = 1
  · subst k
    simp only [pow_one,show ¬2 ≤ 1 by decide,if_false,one_pow,mul_one,
      Nat.sub_self,pow_zero,one_mul]
    exact (ceiling_spec _ (by positivity : 0 < (p-1)^(r+1))).trans
      (Nat.mul_le_mul_right _ (le_max_left _ _))
  have two : (p^2)^r * 2^(r+1) ≤ cost r p * (p*(p-1))^(r+1) :=
    (ceiling_spec _ (by positivity : 0 < (p*(p-1))^(r+1))).trans
      (Nat.mul_le_mul_right _ (le_max_right _ _))
  have more : (p^(k-2))^r ≤ (p^(k-2))^(r+1) :=
    Nat.pow_le_pow_right (by positivity) (by omega)
  rw [if_pos (by omega : 2 ≤ k)]
  calc
    _ = ((p^2)^r*2^(r+1)) * (p^(k-2))^r := by
      rw [mul_right_comm _ (2^(r+1)),← mul_pow,← pow_add,Nat.add_sub_of_le (by omega)]
    _ ≤ _ := (Nat.mul_le_mul two more).trans (by
      rw [mul_assoc,← mul_pow,mul_right_comm p,← pow_succ',show k-2+1=k-1 by omega])

theorem cap {N : ℕ} (r : ℕ) (on : Odd N) :
    (∏ p ∈ N.primeFactors, cost r p) ≤ factor r := by
  have eq : (∏ p ∈ N.primeFactors, cost r p) =
      ∏ p ∈ N.primeFactors ∩ small r, cost r p := by
    rw [← filter_mem_eq_inter,prod_filter]
    apply prod_congr rfl
    intro p hp
    obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hp
    have lo : 3 ≤ p := by
      have ne : p ≠ 2 := fun eq => on.not_two_dvd_nat (eq ▸ dvd)
      have := pr.two_le
      omega
    split
    · rfl
    · rename_i no
      apply unit_cost
      by_contra! le
      exact no (mem_filter.mpr ⟨mem_range.mpr (by omega),pr,lo⟩)
  rw [eq,factor]
  exact prod_le_prod_of_subset_of_one_le' inter_subset_right
    (fun p _ _ => positive r p)

theorem factor_pos (r : ℕ) : 0 < factor r := by
  unfold factor
  exact prod_pos (fun i _ => positive r i)

theorem odd_size {N : ℕ} (r : ℕ) (on : Odd N) :
    N^r * (2^(repeated N).card)^(r+1) ≤ factor r * N.totient^(r+1) := by
  have hn := on.pos.ne'
  have fac : (∏ p ∈ N.primeFactors, p ^ N.factorization p) = N :=
    Nat.factorization_prod_pow_eq_self hn
  have corners : (2 : ℕ) ^ (repeated N).card =
      ∏ p ∈ N.primeFactors, if p^2 ∣ N then 2 else 1 := by
    rw [← prod_filter,prod_const]
    rfl
  apply le_trans _ (Nat.mul_le_mul_right (N.totient^(r+1)) (cap r on))
  rw [corners,Nat.totient_eq_prod_factorization hn,Nat.prod_factorization_eq_prod_primeFactors,
    ← prod_pow,← prod_pow]
  nth_rw 1 [← fac]
  rw [← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod'
  intro p hp
  obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hp
  have ne : p ≠ 2 := fun eq => on.not_two_dvd_nat (eq ▸ dvd)
  have lo : 3 ≤ p := by have := pr.two_le; omega
  have one : 1 ≤ N.factorization p :=
    (pr.pow_dvd_iff_le_factorization hn).mp (by simpa only [pow_one] using dvd)
  simp only [pr.pow_dvd_iff_le_factorization hn]
  exact local_bound r lo one

theorem size_of_degree {N C : ℕ} (r : ℕ) (on : Odd N)
    (deg : N.totient ≤ C * 2 ^ (repeated N).card) :
    N^r ≤ factor r * C^(r+1) := by
  have h := (odd_size r on).trans (Nat.mul_le_mul_left (factor r) (Nat.pow_le_pow_left deg (r+1)))
  rw [mul_pow C,← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

variable {K : Type*} [Field K] [CharP K 2]
    {N M a D D₀ r : ℕ} {double delta : Bool} [NeZero N]

/-- Raising the index to the r-th power keeps the cutoff integral. -/
def threshold (r D₀ : ℕ) :=
  (4*D₀)^r * (factor r * (8*∑ d ∈ D₀.divisors, d)^(r+1))^2

theorem excludes (on : Odd N) (pos : 0 < D₀) (hr : 0 < r)
    (large : threshold r D₀ ≤ (2^a*N)^r) : ¬Tests K a N D₀ := by
  rintro ⟨D,M,b,t,d,cp,hz,om,ml,ms,dy,od,sf,first,second⟩
  apply large.not_gt
  unfold threshold
  by_cases hn : 1 < N
  · have degree : N.totient ≤ 8*2^(repeated N).card * ∑ j ∈ D.divisors, j := by
      have raw := first hn
      rw [ml hn] at raw hz
      exact first_bound on hn od.pos cp (RawDescent.to_test hz hn on od sf cp raw)
    rw [mul_right_comm] at degree
    have bound := size_of_degree r on degree
    have up : (∑ j ∈ D.divisors, j) ≤ ∑ j ∈ D₀.divisors, j :=
      sum_le_sum_of_subset (Nat.divisors_subset_of_dvd pos.ne' d)
    have lo : N^r ≤ factor r * (8*∑ j ∈ D₀.divisors,j)^(r+1) :=
      bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 up) (r+1)))
    have div : N ∣ M := by rw [ml hn]; exact dvd_mul_right _ _
    have upper : M ≤ N*D₀ := by rw [ml hn]; exact Nat.mul_le_mul_left _ (Nat.le_of_dvd pos d)
    have lim : 2^a < 4*N*D₀ := by
      refine LargeTwo.large hz om div upper rfl dy ?_ hn
      intro h _
      simpa only [TwoTest,if_neg hn.ne'] using second h
    calc
      _ < (4*N*D₀*N)^r := Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_right lim on.pos) hr.ne'
      _ = (4*D₀)^r*(N^r)^2 := by
        rw [show 4*N*D₀*N=4*D₀*N^2 by ring,mul_pow,pow_right_comm N]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo 2)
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
      _ < (36*D₀)^r := Nat.pow_lt_pow_left lim hr.ne'
      _ = (4*D₀)^r*(3^r)^2 := by
        rw [show 36*D₀=4*D₀*3^2 by ring,mul_pow,pow_right_comm 3]
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        calc
          _ ≤ 3^(r+1) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 1*3^(r+1) := by rw [one_mul]
          _ ≤ _ := Nat.mul_le_mul (factor_pos r) (Nat.pow_le_pow_left (by omega) _)

theorem impossible (on : Odd N) (pos : 0 < D₀) (d : D ∣ D₀) (cp : N.Coprime D)
    (od : Odd D) (sf : Squarefree D) (om : Odd M) (hm : 1 < M)
    (ml : 1 < N → M = N*D) (ms : N = 1 → 3 ∣ M ∧ M ≤ 3*D₀)
    (hr : 0 < r) (large : threshold r D₀ ≤ (2^a*N)^r)
    (root : ∃ t : K, IsPrimitiveRoot t M) : ¬Data K M N a double delta :=
  fun h => excludes on pos hr large (CyclicBroad.tests on d cp od sf om hm ml ms root h)

#print axioms unit_cost
#print axioms odd_size
#print axioms excludes
#print axioms impossible
end FirstPrimes.CyclicPowers
