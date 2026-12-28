import FirstPrimes.TargetEquivalence

namespace FirstPrimes.TargetControls
open FirstPrimes.Lucas FirstPrimes.LucasTarget FirstPrimes.TargetEquivalence Finset

theorem five : ¬ ∃ p : ℕ, OddAt 1 1 p 5 := by
  rintro ⟨p,⟨_,hd,d,_⟩,_⟩
  apply hd
  rw [show (1:ℤ)^2+4*1=U 1 1 5 by decide]
  exact d

theorem twelve : ¬ ∃ p : ℕ, OddAt 1 1 p 12 := by
  rintro ⟨p,⟨pp,_⟩,o⟩
  have odd := (exact_odd pp (show U (1:ℤ) 1 12 ≠ 0 by decide)).mp o
  exact (non_square _).mpr ⟨p,pp,odd⟩ ⟨12,by decide⟩

set_option maxRecDepth 5000 in
theorem thirteen : OddAt 1 1 233 13 := by
  have v : ∀ i ∈ Ico 1 13, ¬ (233:ℤ) ∣ U (1:ℤ) 1 i := by decide +kernel
  exact ⟨⟨by decide,by decide,by decide,fun i hi lt => v i (mem_Ico.mpr ⟨hi,lt⟩)⟩,
    0,by decide⟩

theorem pell_value : U (2:ℤ) 1 30 = 107578520350 := by
  rw [show 30=15*2 by decide,U_mul]
  decide +kernel

theorem pell_only (p : ℕ) (hp : PrimitiveAt 2 1 p 30) : p=31 := by
  obtain ⟨pp,_,d,old⟩ := hp
  rw [pell_value,Int.natCast_dvd] at d
  have r : p ∣ 31^2 * ((U (2:ℤ) 1 6).natAbs *
      ((U (2:ℤ) 1 10).natAbs * (U (2:ℤ) 1 15).natAbs)) := by
    apply dvd_trans d
    exact ⟨290,by decide⟩
  have t (j : ℕ) (hj : 0<j) (lt : j<30) : ¬p ∣ (U (2:ℤ) 1 j).natAbs := by
    rw [← Int.natCast_dvd];exact old j hj lt
  rw [pp.dvd_mul,pp.dvd_mul,pp.dvd_mul] at r
  have h := r.resolve_right (not_or.mpr ⟨t _ (by decide) (by decide),
    not_or.mpr ⟨t _ (by decide) (by decide),t _ (by decide) (by decide)⟩⟩)
  exact ((Nat.dvd_prime (by decide : Nat.Prime 31)).mp (pp.dvd_of_dvd_pow h)).resolve_left pp.ne_one

theorem pell_thirty : ¬ ∃ p : ℕ, OddAt 2 1 p 30 := by
  rintro ⟨p,hp,k,d,bad⟩
  have := pell_only p hp
  subst p
  rw [pell_value] at d bad
  by_cases e : k=0
  · subst k;exact bad (by decide)
  · have dv : (31:ℤ)^3 ∣ 107578520350 := (pow_dvd_pow _ (by omega : 3 ≤ 2*k+1)).trans d
    exact (by decide : ¬ (31:ℤ)^3 ∣ 107578520350) dv

theorem too_broad : ¬ Covers 30 := by
  intro c
  exact pell_thirty (c 2 1 ⟨by decide,by decide,isCoprime_one_right,by decide⟩)

theorem pell_witness : PrimitiveAt 2 1 31 30 ∧
    (31:ℤ)^2 ∣ U 2 1 30 ∧ ¬ (31:ℤ)^3 ∣ U 2 1 30 := by
  have h : (31:ℤ) ∣ U 2 1 30 := by rw [pell_value];decide
  have d : ¬ (31:ℤ) ∣ 2^2+4*1 := by decide
  have p : Nat.Prime 31 := by decide
  have r := (compress (by decide : 0<30) p d h).mpr (by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hq
    have v : q ∈ Icc 2 30 := mem_Icc.mpr ⟨prime.two_le,Nat.le_of_dvd (by decide) dvd⟩
    have ok : ∀ r ∈ Icc 2 30, r.Prime → r ∣ 30 → r=2 ∨ r=3 ∨ r=5 := by decide +kernel
    rcases ok q v prime dvd with rfl|rfl|rfl <;> decide +kernel)
  exact ⟨⟨p,d,h,fun i hi lt => r i (mem_Ico.mpr ⟨hi,lt⟩)⟩,by rw [pell_value];decide⟩

theorem cube_witness : Admissible 31 29 ∧ OddAt 31 29 17 18 ∧
    (17:ℤ)^3 ∣ U 31 29 18 ∧ ¬ (17:ℤ)^4 ∣ U 31 29 18 := by
  have c : IsCoprime (31:ℤ) 29 := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
  have v : ∀ i ∈ Ico 1 18, ¬ (17:ℤ) ∣ U (31:ℤ) 29 i := by decide +kernel
  have e : U (31:ℤ) 29 18 = 35833581497429443700620560 := by decide +kernel
  refine ⟨⟨by decide,c,by decide,by decide,by decide⟩,⟨⟨by decide,by decide,by rw [e];decide,
      fun i hi lt => v i (mem_Ico.mpr ⟨hi,lt⟩)⟩,1,?_⟩,?_⟩ <;> rw [e] <;> decide

set_option maxRecDepth 5000 in
theorem mixed : Admissible 1 21 ∧ PrimitiveAt 1 21 13 14 ∧
    (13:ℤ)^2 ∣ U 1 21 14 ∧ ¬ (13:ℤ)^3 ∣ U 1 21 14 ∧ OddAt 1 21 421 14 := by
  have a : ∀ i ∈ Ico 1 14, ¬ (13:ℤ) ∣ U (1:ℤ) 21 i := by decide +kernel
  have b : ∀ i ∈ Ico 1 14, ¬ (421:ℤ) ∣ U (1:ℤ) 21 i := by decide +kernel
  exact ⟨⟨by decide,isCoprime_one_left,by decide,by decide,by decide⟩,
    ⟨by decide,by decide,by decide,fun i hi lt => a i (mem_Ico.mpr ⟨hi,lt⟩)⟩,
    by decide,by decide,
    ⟨by decide,by decide,by decide,fun i hi lt => b i (mem_Ico.mpr ⟨hi,lt⟩)⟩,0,by decide⟩

end FirstPrimes.TargetControls
