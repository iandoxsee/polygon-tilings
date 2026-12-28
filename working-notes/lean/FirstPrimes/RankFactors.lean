import FirstPrimes.TargetFactors

/-! Construct the positive divisor factors without presupposing a
cyclotomic factorization. Each prime power is counted at its first index. -/
namespace FirstPrimes.RankFactors
open FirstPrimes.Lucas FirstPrimes.LucasTarget FirstPrimes.CycloOrder Finset

variable {P C : ℤ} {n r p k : ℕ}

theorem coefficient (cp : IsCoprime P C) (hp : p.Prime) (hr : 0<r)
    (d : (p:ℤ) ∣ U P C r) : ¬ (p:ℤ) ∣ C := by
  intro hc
  have pr := Nat.prime_iff_prime_int.mp hp
  have np : ¬(p:ℤ) ∣ P := by
    intro h
    obtain ⟨a,b,r⟩ := cp
    exact pr.not_dvd_one (r ▸ dvd_add (dvd_mul_of_dvd_right h a) (dvd_mul_of_dvd_right hc b))
  induction r using Nat.twoStepInduction with
  | zero => omega
  | one => exact pr.not_dvd_one d
  | more i _ ih =>
    rw [U.eq_3] at d
    exact ih (by omega) ((pr.dvd_or_dvd
      ((dvd_add_left (dvd_mul_of_dvd_left hc _)).mp d)).resolve_left np)

theorem rank_power (cp : IsCoprime P C) (hp : p.Prime) (hk : 0<k)
    (hr : 0<r) (hd : (p:ℤ)^k ∣ U P C r)
    (first : ∀ i : ℕ, 0 < i → i < r → ¬ (p:ℤ)^k ∣ U P C i)
    (hit : (p:ℤ)^k ∣ U P C n) : r ∣ n := by
  have pr := Nat.prime_iff_prime_int.mp hp
  have d := (dvd_pow_self (p:ℤ) hk.ne').trans hd
  have next : ¬ (p:ℤ) ∣ U P C (r+1) := by
    intro bad
    have hpow : (p:ℤ) ∣ (-C)^r := by
      rw [← cassini]
      exact dvd_sub (dvd_sub (dvd_pow bad (by decide)) (dvd_mul_of_dvd_right bad _))
        (dvd_mul_of_dvd_right (dvd_pow d (by decide)) _)
    exact coefficient cp hp hr d (dvd_neg.mp (pr.dvd_of_dvd_pow hpow))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ r
    · have : n=0 ∨ n=r := by
        by_contra! g
        exact first n (by omega) (by omega) hit
      rcases this with rfl|rfl
      · exact dvd_zero _
      · exact dvd_refl _
    obtain ⟨j,hj⟩ : ∃ j, n = r+j+1 := ⟨n-r-1, by omega⟩
    rw [hj,U_shift] at hit
    have t := pr.pow_dvd_of_dvd_mul_left k next
      ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd C) (U P C j))).mp hit)
    rw [hj,Nat.add_assoc]
    exact dvd_add (dvd_refl _) (ih (j+1) (by omega) t)

open scoped Classical in
noncomputable def entry (P C : ℤ) (p k : ℕ) :=
  if h : ∃ i : ℕ, 0 < i ∧ (p:ℤ)^k ∣ U P C i then Nat.find h else 0

theorem located (cp : IsCoprime P C) (hp : p.Prime) (hk : 0<k)
    (hn : 0<n) (hit : (p:ℤ)^k ∣ U P C n) :
    1 < entry P C p k ∧ entry P C p k ∣ n ∧
      (p:ℤ)^k ∣ U P C (entry P C p k) := by
  classical
  let h : ∃ i : ℕ, 0 < i ∧ (p:ℤ)^k ∣ U P C i := ⟨n,hn,hit⟩
  rw [entry,dif_pos h]
  obtain ⟨t,u⟩ := Nat.find_spec h
  have ne : Nat.find h ≠ 1 := by
    intro g;rw [g] at u
    exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one ((dvd_pow_self _ hk.ne').trans u)
  exact ⟨by omega,rank_power cp hp hk t u (fun i hi il di =>
    Nat.find_min h il ⟨hi,di⟩) hit,u⟩

noncomputable def weight (P C : ℤ) (i p : ℕ) : ℕ :=
  ((Icc 1 ((U P C i).natAbs.factorization p)).filter
    (fun k => entry P C p k = i)).card

noncomputable def part (P C : ℤ) (i : ℕ) :=
  ∏ p ∈ (U P C i).natAbs.primeFactors, p ^ weight P C i p

theorem part_pos (P C : ℤ) (i : ℕ) : 0 < part P C i :=
  prod_pos fun _ hp => pow_pos (Nat.mem_primeFactors.mp hp).1.pos _

theorem valuation (a : Admissible P C) (hn : 0<n) (hp : p.Prime) :
    (part P C n).factorization p = weight P C n p := by
  have ne := Int.natAbs_ne_zero.mpr (positive a.pos a.disc hn).ne'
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

theorem count (a : Admissible P C) (hn : 0<n) (hp : p.Prime) :
    ∑ i ∈ n.divisors.erase 1, weight P C i p = (U P C n).natAbs.factorization p := by
  let f := entry P C p
  let s := Icc 1 ((U P C n).natAbs.factorization p)
  have test (i k : ℕ) (hi : 0 < i) :
      k ≤ (U P C i).natAbs.factorization p ↔ (p:ℤ)^k ∣ U P C i := by
    rw [← Nat.cast_pow,Int.natCast_dvd,hp.pow_dvd_iff_le_factorization
      (Int.natAbs_ne_zero.mpr (positive a.pos a.disc hi).ne')]
  have mem (k : ℕ) (hk : k ∈ s) := located a.cop hp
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

noncomputable def A (P C : ℤ) (i : ℕ) : ℤ := part P C i

theorem factors (a : Admissible P C) : Factors P C (A P C) := by
  intro n hn
  have u := positive a.pos a.disc hn
  have t : (U P C n).natAbs = ∏ i ∈ n.divisors.erase 1, part P C i := by
    apply Nat.eq_of_factorization_eq (Int.natAbs_ne_zero.mpr u.ne') (prod_pos (fun _ _ => part_pos _ _ _)).ne'
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_prod_apply (fun _ _ => (part_pos _ _ _).ne'),← count a hn hp]
      apply sum_congr rfl
      intro i hi
      exact (valuation a (Nat.pos_of_dvd_of_pos
        (Nat.mem_divisors.mp (mem_erase.mp hi).2).1 hn) hp).symm
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]
  unfold A
  rw [← Nat.cast_prod,← t,Int.natAbs_of_nonneg u.le]

theorem unconditional (a : Admissible P C) (hn : 1<n) :
    (∃ p, OddAt P C p n) ↔ ¬ IsSquare (remove (part P C n) n) := by
  simpa only [A,Int.natAbs_natCast] using TargetFactors.cyclotomic_iff a hn (factors a)

end FirstPrimes.RankFactors
