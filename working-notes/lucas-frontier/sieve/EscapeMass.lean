import SignedFactors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient

/-! A global obstruction to failures in terms of the radical of a Lucas term.

A prime appearing only once in U_n cannot divide the nth factor at
a failure, unless it is n itself and divides the discriminant. The
argument uses the divisor factorization for both signs of the
discriminant. We use additive coefficient C = -Q.

Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.EscapeMass
open FirstPrimes.Lucas FirstPrimes.CycloOrder FirstPrimes.CyclotomicValuation

def rad (u : ℕ) := ∏ p ∈ u.primeFactors, p

theorem rad_sqfree (u : ℕ) : Squarefree (rad u) := by
  unfold rad
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb ne
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
        (Nat.prime_of_mem_primeFactors hb)).mpr ne)
  · intro p hp
    exact (Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp)).squarefree

/-- At a prime of the factor, the local estimate is 2 + f ≤ 2e
when f ≤ e and 2 ≤ e. One copy in the correction suffices if e = 1. -/
theorem mass_dvd {u f B : ℕ} (hu : u ≠ 0) (hb : B ≠ 0) (hf : f ∣ u)
    (local_test : ∀ p : ℕ, p.Prime → p ∣ f → p ∣ B ∨ p^2 ∣ u) :
    (rad u)^2 * f ∣ B * u^2 := by
  have hr : rad u ≠ 0 := ne_zero_of_dvd_ne_zero hu (Nat.prod_primeFactors_dvd u)
  have hf0 := ne_zero_of_dvd_ne_zero hu hf
  apply (Nat.factorization_le_iff_dvd
    (mul_ne_zero (pow_ne_zero _ hr) hf0) (mul_ne_zero hb (pow_ne_zero _ hu))).mp
  intro p
  rw [Nat.factorization_mul (pow_ne_zero _ hr) hf0, Nat.factorization_mul hb (pow_ne_zero _ hu)]
  simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  have er := (Nat.factorization_le_iff_dvd hr hu).mpr (Nat.prod_primeFactors_dvd u) p
  have ef := (Nat.factorization_le_iff_dvd hf0 hu).mpr hf p
  have one := (Nat.squarefree_iff_factorization_le_one hr).mp (rad_sqfree u) p
  by_cases hp : p.Prime
  · by_cases h : p ∣ f
    · rcases local_test p hp h with d | d
      · have := hp.factorization_pos_of_dvd hb d
        omega
      · have := (hp.pow_dvd_iff_le_factorization hu).mp d
        omega
    · rw [Nat.factorization_eq_zero_of_not_dvd h]
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
        Nat.factorization_eq_zero_of_not_prime _ hp]
    omega

variable {P C : ℤ} {A : ℕ → ℤ} {n p : ℕ}

/-- An earlier hit at a proper divisor already supplies the second copy. -/
theorem twice (fac : Factors P C A) (hn : 1 < n) (hu : U P C n ≠ 0)
    (hit : (p:ℤ) ∣ A n) {j : ℕ} (dj : j ∣ n) (lt : j < n)
    (early : (p:ℤ) ∣ U P C j) : (p:ℤ)^2 ∣ U P C n := by
  obtain ⟨k,hk⟩ := dj
  have d := hit.trans (cofactor fac hn hu hk lt)
  rw [hk,U_mul,sq]
  exact mul_dvd_mul early d

/-- The sole possible index-prime exception is a ramified prime index.
With distinct residual roots, Frobenius gives a hit already at n/p.
With coincident roots, p itself is a hit. This includes p = 2. -/
theorem index_prime (fac : Factors P C A) (hn : 1 < n) (hu : U P C n ≠ 0)
    (cp : IsCoprime P C) (hp : p.Prime) (hit : (p:ℤ) ∣ A n) (index : p ∣ n) :
    (p = n ∧ (p:ℤ) ∣ P^2+4*C) ∨ (p:ℤ)^2 ∣ U P C n := by
  haveI : Fact p.Prime := ⟨hp⟩
  let F := AlgebraicClosure (ZMod p)
  obtain ⟨a,b,hs,ht⟩ := roots F P C
  by_cases eq : a = b
  · subst b
    have ha := (mul_ne_zero_iff.mp (unit_roots fac hn cp hit a a hs ht)).1
    have hc : (C:F) = -(a*a) := by rw [ht,neg_neg]
    rcases (Nat.le_of_dvd (by omega) index).eq_or_lt with same | lt
    · left
      refine ⟨same,(CharP.intCast_eq_zero_iff F p _).mp ?_⟩
      push_cast
      rw [← hs,hc]
      ring
    · right
      apply twice fac hn hu hit index lt
      apply (CharP.intCast_eq_zero_iff F p _).mp
      apply mul_left_cancel₀ ha
      rw [repeated P C a hs.symm hc, CharP.cast_eq_zero F p, zero_mul, mul_zero]
  · right
    apply twice fac hn hu hit (Nat.div_dvd_of_dvd index) (Nat.div_lt_self (by omega) hp.one_lt)
    have h : a^(n/p) = b^(n/p) := by
      apply (frobenius F p).injective
      rw [frobenius_def,frobenius_def,← pow_mul,← pow_mul,Nat.div_mul_cancel index]
      exact power_eq fac hn hit a b hs ht
    apply (CharP.intCast_eq_zero_iff F p _).mp
    apply mul_left_cancel₀ (sub_ne_zero.mpr eq)
    rw [(binet P C a b hs ht _).1,h,sub_self,mul_zero]

def correction (P C : ℤ) (n : ℕ) :=
  if n.Prime ∧ (n:ℤ) ∣ P^2+4*C then n else 1

theorem correction_dvd (P C : ℤ) (n : ℕ) : correction P C n ∣ n := by
  unfold correction
  split <;> simp

/-- No growth estimate is used here. Even the absence of a primitive
prime of exact valuation one is enough. -/
theorem failure_dvd (fac : Factors P C A) (hn : 1 < n) (hu : U P C n ≠ 0)
    (cp : IsCoprime P C)
    (bad : ∀ q, PrimitiveAt P C q n → (q:ℤ)^2 ∣ U P C n) :
    (rad (U P C n).natAbs)^2 * (A n).natAbs ∣ correction P C n * (U P C n).natAbs^2 := by
  have hd : A n ∣ U P C n := by rw [factor_split fac hn]; exact dvd_mul_right _ _
  apply mass_dvd (Int.natAbs_ne_zero.mpr hu)
    (ne_zero_of_dvd_ne_zero (by omega : n ≠ 0) (correction_dvd _ _ _))
    (Int.natAbs_dvd_natAbs.mpr hd)
  intro p hp h
  have hit := Int.natCast_dvd.mpr h
  rw [← Int.natCast_dvd (m:=p^2),Nat.cast_pow]
  by_cases index : p ∣ n
  · rcases index_prime fac hn hu cp hp hit index with ⟨rfl,disc⟩ | twice_hit
    · left
      rw [correction,if_pos ⟨hp,disc⟩]
    · exact Or.inr twice_hit
  · haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨disc,rk⟩ := primitive fac hn hu cp hit index
    exact Or.inr (bad p ⟨hp,disc,hit.trans hd,fun i hi lt d =>
      lt.not_ge (Nat.le_of_dvd hi ((rk i).mp d))⟩)

theorem failure_simple (bad : ¬ ∃ q, OddAt P C q n) :
    ∀ q, PrimitiveAt P C q n → (q:ℤ)^2 ∣ U P C n := by
  intro q prim
  by_contra h
  exact bad ⟨q,prim,0,by simpa using prim.2.2.1,h⟩

/-- Unconditional bridge for the actual signed factorization of a Lucas
recurrence. The inequality also holds with n in place of correction. -/
theorem failure_mass (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) (bad : ¬ ∃ q, OddAt P C q n) :
    (rad (U P C n).natAbs)^2 * (signedPart P C n).natAbs ≤
      correction P C n * (U P C n).natAbs^2 := by
  have hu := nz n (by omega)
  have hB := Nat.pos_of_dvd_of_pos (correction_dvd P C n) (by omega)
  exact Nat.le_of_dvd (mul_pos hB (pow_pos (Int.natAbs_pos.mpr hu) _))
    (failure_dvd (signed_factors cp nz) hn hu cp (failure_simple bad))

theorem mass_index (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) (bad : ¬ ∃ q, OddAt P C q n) :
    (rad (U P C n).natAbs)^2 * (signedPart P C n).natAbs ≤
      n * (U P C n).natAbs^2 :=
  (failure_mass cp nz hn bad).trans (Nat.mul_le_mul_right _
    (Nat.le_of_dvd (by omega) (correction_dvd _ _ _)))

theorem correction_one (hΔ : P^2+4*C ≠ 0) (large : (P^2+4*C).natAbs < n) :
    correction P C n = 1 := by
  apply if_neg
  rintro ⟨_,d⟩
  exact large.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ) (Int.natCast_dvd.mp d))

noncomputable def loss (u : ℕ) : ℝ := Real.log u - Real.log (rad u)

/-- Any large failure forces radical loss at least half of the log
of the absolute value of the nth factor. -/
theorem failure_log (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) (hΔ : P^2+4*C ≠ 0) (large : (P^2+4*C).natAbs < n)
    (bad : ¬ ∃ q, OddAt P C q n) :
    Real.log (signedPart P C n).natAbs ≤ 2 * loss (U P C n).natAbs := by
  have hu := nz n (by omega)
  have hd : signedPart P C n ∣ U P C n := by
    rw [factor_split (signed_factors cp nz) hn]
    exact dvd_mul_right _ _
  have hf : (0:ℝ) < (signedPart P C n).natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (ne_zero_of_dvd_ne_zero hu hd)
  have hr : (0:ℝ) < rad (U P C n).natAbs := by
    exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _) (Int.natAbs_pos.mpr hu)
  have hm := failure_mass cp nz hn bad
  rw [correction_one hΔ large,one_mul] at hm
  have h := Real.log_le_log (mul_pos (pow_pos hr 2) hf)
    (show (rad (U P C n).natAbs:ℝ)^2 * (signedPart P C n).natAbs ≤
      ((U P C n).natAbs:ℝ)^2 by exact_mod_cast hm)
  rw [Real.log_mul (pow_pos hr 2).ne' hf.ne',Real.log_pow,Real.log_pow] at h
  unfold loss
  norm_num only [Nat.cast_ofNat] at h
  linarith

/-- Conditional cutoff. The growth and radical estimates are separate
hypotheses, each uniform in the entire tail of the fixed sequence. -/
theorem cutoff {c : ℝ} {B : ℕ} (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hΔ : P^2+4*C ≠ 0)
    (growth : ∀ n : ℕ, B < n → c * (Nat.totient n : ℝ) ≤ Real.log (signedPart P C n).natAbs)
    (saving : ∀ n : ℕ, B < n → 2 * loss (U P C n).natAbs < c * (Nat.totient n : ℝ)) :
    ∀ n : ℕ, max B (P^2+4*C).natAbs < n → ∃ q, OddAt P C q n := by
  intro n hn
  obtain ⟨late,big⟩ := max_lt_iff.mp hn
  by_contra bad
  have one : 1 < n := (show 1 ≤ (P^2+4*C).natAbs from Int.natAbs_pos.mpr hΔ).trans_lt big
  exact (saving n late).not_ge ((growth n late).trans (failure_log cp nz one hΔ big bad))

/-- Moving from n to its radical loses no factor in the totient
when the sampling stride t is retained. -/
theorem totient_rad (hn : 0 < n) :
    n.totient = (n / rad n) * (rad n).totient := by
  have hr : rad n ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' (Nat.prod_primeFactors_dvd _)
  have eq : (rad n).primeFactors = n.primeFactors := by
    apply Finset.Subset.antisymm (Nat.primeFactors_mono (Nat.prod_primeFactors_dvd _) hn.ne')
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      Finset.dvd_prod_of_mem (fun i => i) hp,hr⟩
  rw [Nat.totient_eq_div_primeFactors_mul n,
    Nat.totient_eq_div_primeFactors_mul (rad n),
    Nat.prod_primeFactors_of_squarefree (rad_sqfree n),Nat.div_self (Nat.pos_of_ne_zero hr),
    one_mul,eq]
  rfl

/-- At every sufficiently late failure, the minimum loss on the radical
of U_n scales linearly in the entire sampling stride t = n / rad n.
Only the displayed lower bound on the nth factor is assumed. -/
theorem stride_loss {c : ℝ} (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1 < n) (hΔ : P^2+4*C ≠ 0) (large : (P^2+4*C).natAbs < n)
    (growth : c * (n.totient:ℝ) ≤ Real.log (signedPart P C n).natAbs)
    (bad : ¬ ∃ q, OddAt P C q n) :
    c * ((n / rad n : ℕ):ℝ) * ((rad n).totient:ℝ) ≤ 2 * loss (U P C n).natAbs := by
  rw [mul_assoc,← Nat.cast_mul,← totient_rad (by omega : 0 < n)]
  exact growth.trans (failure_log cp nz hn hΔ large bad)

#print axioms totient_rad
#print axioms stride_loss
#print axioms mass_dvd
#print axioms index_prime
#print axioms failure_dvd
#print axioms failure_mass
#print axioms mass_index
#print axioms failure_log
#print axioms cutoff

end FirstPrimes.EscapeMass
