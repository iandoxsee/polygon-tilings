import CyclicExamples
import GeneralFamilies

/-! End-to-end parameterized cutoff for the positive 4∥Q and 8∥Q families.
The parameter r can be chosen after D₀ is known. No estimate for the
growth of σ is required. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.GeneralPowers
open SplitLucas SplitFamilies TargetEquivalence CyclicPowers
variable {P Q u : ℤ} {D₀ n r : ℕ} {double : Bool}

theorem lower (od : Odd D₀) (hr : 0 < r)
    (lo : threshold r D₀ ≤ n^r) : 3 < n := by
  have one : 1 ≤ ∑ j ∈ D₀.divisors, j :=
    Finset.single_le_sum (f:=fun j : ℕ => j) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_divisors.mpr od.pos.ne')
  have h : 1 ≤ (factor r * (8*∑ d ∈ D₀.divisors, d)^(r+1))^2 := by
    have := factor_pos r
    exact Nat.one_le_pow _ _ (by positivity)
  have h₁ : 3^r < threshold r D₀ :=
    lt_of_lt_of_le (Nat.pow_lt_pow_left (by have := od.pos; omega : 3 < 4*D₀) hr.ne')
      (Nat.le_mul_of_pos_right _ h)
  exact lt_of_not_ge (fun le => h₁.not_ge (lo.trans (Nat.pow_le_pow_left le r)))

theorem positive_case (od : Odd D₀) (sf : Squarefree D₀) (hu : Odd u)
    (shape : Q = parameter D₀ double u) (co : P.gcd Q = 1)
    (hp : 0 < P) (disc : 4*Q < P^2) (hr : 0 < r)
    (lo : threshold r D₀ ≤ n^r) : Witness P Q n := by
  have hn := lower od hr lo
  obtain ⟨a,N,on,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  letI : NeZero N := ⟨on.pos.ne'⟩
  obtain ⟨M,D,d,cp,om,hm,dn,dd,ml,ms⟩ := GeneralData.levels on od sf
  by_contra fail
  obtain ⟨root,h⟩ := GeneralFamilies.rows on om hm dn dd hn hu shape co hp disc fail
  exact CyclicPowers.impossible on od.pos d cp (od.of_dvd_nat d) (sf.squarefree_of_dvd d)
    om hm ml ms hr lo root h

theorem uniform (od : Odd D₀) (sf : Squarefree D₀) (hu : Odd u)
    (shape : Q = parameter D₀ double u) (co : P.gcd Q = 1)
    (disc : 4*Q < P^2) (hr : 0 < r) (lo : threshold r D₀ ≤ n^r) :
    Witness P Q n := by
  have nn : 0 ≤ Q := by rw [shape,parameter]; split <;> positivity
  rcases lt_trichotomy 0 P with h|h|h
  · exact positive_case od sf hu shape co h disc hr lo
  · rw [← h] at disc
    norm_num at disc
    omega
  · obtain ⟨q,pr,dis,rank,odd⟩ := positive_case od sf hu shape
      (P := -P) (by simpa using co) (neg_pos.mpr h) (by rwa [neg_sq]) hr lo
    rw [neg_sq] at dis
    refine ⟨q,pr,dis,fun j => ?_,?_⟩
    · simpa only [minus,reflect_abs] using rank j
    · simpa only [minus,reflect_abs] using odd

/-- Choose any admissible exponent for the same squarefree part. -/
theorem explicit (pos : 0 < Q) (four : 4 ∣ Q) (sixteen : ¬16 ∣ Q) :
    ∃ D₀ : ℕ, Odd D₀ ∧ Squarefree D₀ ∧ 4*D₀ ≤ Q.natAbs ∧
      ∀ P : ℤ, P.gcd Q = 1 → 4*Q < P^2 → ∀ (n r : ℕ), 0 < r →
      (4*D₀)^r * (factor r * (8*∑ d ∈ D₀.divisors, d)^(r+1))^2 ≤ n^r →
      ∃ ℓ : ℕ, ℓ.Prime ∧ ¬ ℓ ∣ (P^2-4*Q).natAbs ∧
        (∀ j : ℕ, ℓ ∣ (W P Q j).natAbs ↔ n ∣ j) ∧
        Odd ((W P Q n).natAbs.factorization ℓ) := by
  obtain ⟨d,b,u,ou,od,sf,bound,eq⟩ := GeneralData.shape_sharp pos four sixteen
  exact ⟨d,od,sf,bound,fun _ co disc _ _ hr lo => uniform od sf ou eq co disc hr lo⟩

theorem five (hu : Odd u) (shape : Q = parameter 5 double u)
    (co : P.gcd Q = 1) (disc : 4*Q < P^2) (lo : 4180116 ≤ n) : Witness P Q n :=
  uniform (by decide : Odd 5) (by exact (show Nat.Prime 5 by decide).prime.squarefree) hu shape co disc (by decide : 0 < 3)
    (CyclicPowers.five.2.2.2.trans (Nat.pow_le_pow_left lo _))

theorem fifteen (hu : Odd u) (shape : Q = parameter 15 double u)
    (co : P.gcd Q = 1) (disc : 4*Q < P^2) (lo : 450434035 ≤ n) : Witness P Q n :=
  uniform (by decide : Odd 15) (by
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr
      ⟨Nat.prime_three.prime.squarefree,(show Nat.Prime 5 by decide).prime.squarefree⟩) hu shape co disc (by decide : 0 < 4)
    (CyclicPowers.fifteen.2.2.2.trans (Nat.pow_le_pow_left lo _))

#print axioms uniform
#print axioms explicit
#print axioms five
#print axioms fifteen
end FirstPrimes.GeneralPowers
