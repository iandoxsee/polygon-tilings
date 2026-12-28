import FirstPrimes.ExplicitComparison

/-! Exact norm reduction without a cyclotomic order. The full odd level
determines each separate primitive factor by divisor cancellation. -/
namespace FirstPrimes.NormLayer
open FirstPrimes.Lucas FirstPrimes.LucasTarget FirstPrimes.RankFactors
open FirstPrimes.ExplicitComparison Finset

variable {P C : ℤ} {m : ℕ}

theorem layer (h : Admissible P C) (a : ℕ) (o : Odd m) :
    V P C (2^a*m) = ∏ d ∈ m.divisors, A P C (2^(a+1)*d) := by
  let j := 2^a*m
  have om := Nat.odd_iff.mp o
  have mp : 0<m := by omega
  have jp : 0<j := by unfold j;positivity
  have eq : j*2 = 2^(a+1)*m := by unfold j;rw [pow_succ];ring
  have p : 1<2^(a+1) := one_lt_pow₀ (by decide) (by omega)
  have small : ((j*2).divisors.erase 1).filter (fun d => d ∣ j) = j.divisors.erase 1 := by
    ext i
    simp only [mem_filter,mem_erase,Nat.mem_divisors]
    exact ⟨fun t => ⟨t.1.1,t.2,jp.ne'⟩,fun t =>
      ⟨⟨t.1,dvd_mul_of_dvd_left t.2.1 _,by omega⟩,t.2.1⟩⟩
  have big : ∏ d ∈ m.divisors, A P C (2^(a+1)*d) =
      ∏ d ∈ (j*2).divisors.erase 1 with ¬d ∣ j, A P C d := by
    refine prod_bij (fun d _ => 2^(a+1)*d) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d hd
      have dd := Nat.dvd_of_mem_divisors hd
      have dl := Nat.le_mul_of_pos_right (2^(a+1)) (Nat.pos_of_mem_divisors hd)
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨(lt_of_lt_of_le p dl).ne',
        Nat.mem_divisors.mpr ⟨by rw [eq];exact mul_dvd_mul_left _ dd,by omega⟩⟩,?_⟩
      intro dv
      have dx := dvd_trans (dvd_mul_right (2^(a+1)) d) dv
      rw [pow_succ] at dx
      exact (show ¬2 ∣ m by omega)
        ((mul_dvd_mul_iff_left (by positivity : 2^a≠0)).mp dx)
    · exact fun _ _ _ _ ht => Nat.eq_of_mul_eq_mul_left (by positivity) ht
    · intro d hd
      obtain ⟨l,nd⟩ := mem_filter.mp hd
      obtain ⟨k,hk⟩ := Nat.dvd_of_mem_divisors (mem_erase.mp l).2
      have kp : 0<k := Nat.pos_of_dvd_of_pos ⟨d, hk.trans (mul_comm _ _)⟩ (by omega : 0<j*2)
      have ko : Odd k := by
        rw [Nat.odd_iff]
        by_contra no
        obtain ⟨t,ht⟩ : 2 ∣ k := by omega
        apply nd
        refine ⟨t,?_⟩
        apply Nat.eq_of_mul_eq_mul_right (by decide : 0<2)
        rw [hk,ht];ring
      have pow : 2^(a+1) ∣ d := by
        apply ((Nat.coprime_two_left.mpr ko).pow_left (a+1)).dvd_of_dvd_mul_right
        rw [← hk,eq];exact dvd_mul_right _ _
      obtain ⟨t,rfl⟩ := pow
      rw [eq,mul_assoc] at hk
      exact ⟨t,Nat.mem_divisors.mpr ⟨⟨k,Nat.eq_of_mul_eq_mul_left (by positivity) hk⟩,mp.ne'⟩,rfl⟩
  apply mul_left_cancel₀ (CycloOrder.positive h.pos h.disc jp).ne'
  change U P C j * V P C j = U P C j * _
  rw [← SmallFactors.twice,factors h _ (by omega : 0<j*2),factors h _ jp,
    ← prod_filter_mul_prod_filter_not _ (fun d => d ∣ j),small,big]

theorem full (h : Admissible P C) (a : ℕ) (o : Odd m) :
    V (B P C a) (-(coeff C a^2)) m - 2*(-coeff C a)^m =
    (B P C a + 2*coeff C a) * (∏ d ∈ m.divisors.erase 1, A P C (2^a*d))^2 := by
  have om := Nat.odd_iff.mp o
  have mp : 0<m := by omega
  cases a with
  | zero =>
    simp only [B,coeff,if_true,Nat.zero_sub,pow_zero,one_mul]
    rw [show C^2=(-C)^2 by ring,← V_mul,mul_comm 2,doubling,
      ← factors h _ mp,show V P C 2 = P^2+2*C by simp [V];ring]
    linear_combination sampled_discriminant P C m
  | succ a =>
    have h0 := layer h a (show Odd 1 by decide)
    simp at h0
    have ha := layer h a o
    rw [← mul_prod_erase _ _ (Nat.one_mem_divisors.mpr mp.ne'),mul_one,← h0] at ha
    simp only [B,coeff,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [← pow_mul,← V_mul,mul_right_comm (2^a) 2 m,doubling,o.neg_pow,← pow_mul,doubling,ha]
    ring

end FirstPrimes.NormLayer
