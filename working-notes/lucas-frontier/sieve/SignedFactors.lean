import FirstPrimes.RankFactors
import LucasValuation

/-! Extend the prime-power entry construction of FirstPrimes.RankFactors
to nonvanishing sequences without a sign restriction. The valuation and
count arguments below are adapted from that file, replacing positivity
by nonvanishing. We then restore the sign at each divisor recursively.
The final theorem uses only the recurrence, coprimality, nonvanishing,
and the stated local data. -/

namespace FirstPrimes.CyclotomicValuation
open FirstPrimes.Lucas FirstPrimes.RankFactors Finset
variable {P C Q : ℤ} {n p : ℕ}

theorem signed_valuation (nz : ∀ j, 0 < j → U P C j ≠ 0) (hn : 0<n) (hp : p.Prime) :
    (part P C n).factorization p = weight P C n p := by
  have ne := Int.natAbs_ne_zero.mpr (nz n hn)
  unfold part
  rw [Nat.factorization_prod_apply (fun i hi => pow_ne_zero _
    (Nat.mem_primeFactors.mp hi).1.ne_zero)]
  by_cases d : p ∣ (U P C n).natAbs
  · rw [sum_eq_single_of_mem p (Nat.mem_primeFactors.mpr ⟨hp,d,ne⟩),Nat.factorization_pow_self hp]
    intro b hb e
    rw [(Nat.mem_primeFactors.mp hb).1.factorization_pow,Finsupp.single_eq_of_ne (Ne.symm e)]
  · rw [sum_eq_zero]
    · simp [weight,Nat.factorization_eq_zero_of_not_dvd d]
    intro b hb
    have t : p≠b := by intro h;subst b;exact d (Nat.mem_primeFactors.mp hb).2.1
    rw [(Nat.mem_primeFactors.mp hb).1.factorization_pow,Finsupp.single_eq_of_ne t]

theorem signed_count (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0) (hn : 0<n) (hp : p.Prime) :
    ∑ i ∈ n.divisors.erase 1, weight P C i p = (U P C n).natAbs.factorization p := by
  let f := entry P C p
  let s := Icc 1 ((U P C n).natAbs.factorization p)
  have test (i k : ℕ) (hi : 0 < i) :
      k ≤ (U P C i).natAbs.factorization p ↔ (p:ℤ)^k ∣ U P C i := by
    rw [← Nat.cast_pow,Int.natCast_dvd,hp.pow_dvd_iff_le_factorization
      (Int.natAbs_ne_zero.mpr (nz i hi))]
  have mem (k : ℕ) (hk : k ∈ s) := located cp hp
    (mem_Icc.mp hk).1 hn ((test n k hn).mp (mem_Icc.mp hk).2)
  have wt (i : ℕ) (hi : i ∈ n.divisors.erase 1) :
      weight P C i p = (s.filter (fun k => f k=i)).card := by
    have d := (Nat.mem_divisors.mp (mem_erase.mp hi).2).1
    have pos := Nat.pos_of_dvd_of_pos d hn
    unfold weight
    congr 1
    ext k
    rw [mem_filter,mem_filter]
    refine and_congr_left (fun eq => ?_)
    constructor
    · intro h
      obtain ⟨hk,g⟩ := mem_Icc.mp h
      exact mem_Icc.mpr ⟨hk,(test n k hn).mpr
        (((test i k pos).mp g).trans (U_dvd_of_index_dvd _ _ d))⟩
    · intro h
      have dv := (mem k h).2.2
      change entry P C p k=i at eq
      rw [eq] at dv
      exact mem_Icc.mpr ⟨(mem_Icc.mp h).1,(test i k pos).mpr dv⟩
  rw [sum_congr rfl wt,sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
  · simp [s]
  · intro k hk
    exact mem_erase.mpr ⟨(mem k hk).1.ne',Nat.mem_divisors.mpr ⟨(mem k hk).2.1,hn.ne'⟩⟩

theorem absolute_factors (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 0 < n) :
    (U P C n).natAbs = ∏ i ∈ n.divisors.erase 1, part P C i := by
    apply Nat.eq_of_factorization_eq (Int.natAbs_ne_zero.mpr (nz n hn)) (prod_pos (fun _ _ => part_pos _ _ _)).ne'
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_prod_apply (fun _ _ => (part_pos _ _ _).ne'),← signed_count cp nz hn hp]
      apply sum_congr rfl
      intro i hi
      exact (signed_valuation nz (Nat.pos_of_dvd_of_pos
        (Nat.mem_divisors.mp (mem_erase.mp hi).2).1 hn) hp).symm
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]

def signSlot (P C : ℤ) (n : ℕ) : ℤ :=
  (U P C n).sign * ∏ d ∈ (n.properDivisors.erase 1).attach, signSlot P C d.val
termination_by n
decreasing_by exact (Nat.mem_properDivisors.mp (mem_erase.mp d.property).2).2

theorem sign_slot_sq (nz : ∀ j, 0 < j → U P C j ≠ 0) (hn : 0 < n) :
    signSlot P C n ^ 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [signSlot, prod_attach, mul_pow, ← prod_pow]
    have each : ∀ d ∈ n.properDivisors.erase 1, signSlot P C d ^ 2 = 1 := by
      intro d hd
      have h := (mem_erase.mp hd).2
      exact ih d (Nat.mem_properDivisors.mp h).2 (Nat.pos_of_mem_properDivisors h)
    rw [prod_eq_one each, mul_one]
    rcases lt_or_gt_of_ne (nz n hn) with h|h
    · simp [Int.sign_eq_neg_one_of_neg h]
    · simp [Int.sign_eq_one_of_pos h]

noncomputable def signedPart (P C : ℤ) (j : ℕ) : ℤ :=
  signSlot P C j * part P C j

theorem signed_factors (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (n : ℕ) (hn : 0 < n) :
    U P C n = ∏ d ∈ n.divisors.erase 1, signedPart P C d := by
  by_cases h1 : n = 1
  · subst n
    simp [U]
  have s : ∏ d ∈ n.divisors.erase 1, signSlot P C d = (U P C n).sign := by
    have each : ∀ d ∈ n.properDivisors.erase 1, signSlot P C d ^ 2 = 1 := by
      intro d hd
      exact sign_slot_sq nz (Nat.pos_of_mem_properDivisors (mem_erase.mp hd).2)
    have exc : n ∉ n.properDivisors.erase 1 :=
      fun h => Nat.self_notMem_properDivisors (mem_erase.mp h).2
    rw [← Nat.insert_self_properDivisors hn.ne', erase_insert_of_ne h1, prod_insert exc,
      signSlot, prod_attach, mul_assoc, ← sq, ← prod_pow, prod_eq_one each, mul_one]
  unfold signedPart
  rw [prod_mul_distrib, s, ← Nat.cast_prod, ← absolute_factors cp nz hn, Int.sign_mul_natAbs]

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] [IsLocalRing R]
    {I : Ideal R} [I.IsMaximal] {α β : R}

/-- No positivity, discriminant sign or coefficient parity assumptions.
The coefficient -Q is the second input to the additive convention for U. -/
theorem lucas_signed_factor (hn : 1 < n) (hp : p.Prime) (hI : (p : R) ∈ I)
    (hq : ¬ (p : ℤ) ∣ Q) (hd : ¬ (p : ℤ) ∣ P ^ 2 - 4 * Q)
    (hs : α + β = P) (ht : α * β = Q)
    (cp : IsCoprime P Q) (hun : ∀ j, 0 < j → U P (-Q) j ≠ 0)
    (hit : (p : ℤ) ∣ signedPart P (-Q) n) :
    (p ∣ n → Odd p → (p : R) ∉ I ^ 2 →
      (p : ℤ) ∣ U P (-Q) (n / p) ∧ ¬ (p : ℤ) ^ 2 ∣ signedPart P (-Q) n) ∧
    (¬ p ∣ n →
      (∀ j, 0 < j → ((p : ℤ) ∣ U P (-Q) j ↔ n ∣ j)) ∧
      (∀ k : ℕ, (p : ℤ) ^ k ∣ signedPart P (-Q) n ↔ (p : ℤ) ^ k ∣ U P (-Q) n)) := by
  exact lucas_factor hn hp hI hq hd hs ht hun (signed_factors cp.neg_right hun) hit

#print axioms signed_factors
#print axioms lucas_signed_factor
end FirstPrimes.CyclotomicValuation
