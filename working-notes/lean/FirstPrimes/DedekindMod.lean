import FirstPrimes.PeriodBridge

namespace FirstPrimes.DedekindMod
open FirstPrimes.LeafParity FirstPrimes.Centered FirstPrimes.TripleLift
open FirstPrimes.SawMove FirstPrimes.DirectMove Finset

variable {n : ℕ} [NeZero n]

theorem diagonal (n : ℕ) [NeZero n] :
    12*D n 1 1 = (n:ℚ)^2-3*n+2 := by
  have h (i : ℕ) (hi : i ∈ range n) :
      A (i/(n:ℚ))*A (i/(n:ℚ)) + P (i/(n:ℚ)) = if i=0 then 0 else 1/4 := by
    have hp : (0:ℚ) < n := by exact_mod_cast NeZero.pos n
    have t : (i:ℚ)/n < 1 := (div_lt_iff₀ hp).mpr (by rw [one_mul];exact_mod_cast mem_range.mp hi)
    by_cases e : i=0
    · simp [e,A,P]
    have z : (i:ℚ) ≠ 0 := by exact_mod_cast e
    rw [A,P,Int.fract_eq_self.mpr ⟨by positivity,t⟩,if_neg (div_ne_zero z hp.ne'),if_neg e]
    ring
  have a := sum_congr rfl h
  simp only [sum_add_distrib,show ∀ i : ℕ, (if i=0 then (0:ℚ) else 1/4) =
      1/4 - (if i=0 then 1/4 else 0) by intro i;split <;> norm_num,
    sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_ite_eq',mem_range,
    if_pos (NeZero.pos n)] at a
  have m := moment_one n (NeZero.pos _)
  simp only [moment,D,Int.cast_one,one_mul] at m ⊢
  linear_combination 12*(n:ℚ)*a - 2*m

theorem displacement (c : ℤ) (odd : Odd c) (unit : IsUnit (c:ZMod n)) (i : ZMod n) :
    ∃ z w : ℤ, c*a i-a ((c:ZMod n)*i) = (z:ℚ) ∧ 2*n*a i = (w:ℚ) := by
  by_cases h : i=0
  · exact ⟨0,0,by simp [h,a,A],by simp [h,a,A]⟩
  have t : (c:ZMod n)*i ≠ 0 := mt unit.mul_right_eq_zero.mp h
  obtain ⟨r,hr⟩ := odd
  refine ⟨⌊c*(i.val/(n:ℚ))⌋-r,2*(i.val:ℤ)-n,?_,?_⟩
  · rw [eval h,eval t,← fraction n c i,Int.fract]
    push_cast
    have hc : (c:ℚ)=2*r+1 := by exact_mod_cast hr
    linear_combination -hc/2
  · rw [eval h]
    have hp : (0:ℚ) < n := by exact_mod_cast NeZero.pos n
    push_cast
    field_simp

theorem congruence (c : ℤ) (odd : Odd c) (unit : IsUnit (c:ZMod n)) :
    ∃ m : ℤ, 12*D n c 1 = (m:ℚ) ∧ (n:ℤ) ∣ c*m-(c^2+1) := by
  choose z w e h using displacement c odd unit
  have A1 := diagonal n
  rw [zm] at A1
  simp only [Int.cast_one,one_mul] at A1
  change 12*((n:ℚ)*∑ i : ZMod n, a i * a i) = _ at A1
  have perm : ∑ i : ZMod n, a ((c:ZMod n)*i)*a ((c:ZMod n)*i) = ∑ i : ZMod n, a i * a i :=
    Fintype.sum_equiv (Units.mulLeft unit.unit) _ _ (fun i => rfl)
  have first (i : ZMod n) : 2*(n:ℚ)*(c*(a i*a i) - a ((c:ZMod n)*i)*a i) =
      (z i:ℚ)*w i := by rw [← e,← h];ring
  have second (i : ZMod n) :
      (c:ℚ)^2*(a i*a i)+a ((c:ZMod n)*i)*a ((c:ZMod n)*i)-2*c*(a ((c:ZMod n)*i)*a i) =
      (z i:ℚ)^2 := by rw [← e]; ring
  have f := sum_congr (s₁:=univ) rfl (fun i _ => first i)
  have g := sum_congr (s₁:=univ) rfl (fun i _ => second i)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,perm] at g
  simp only [sum_sub_distrib,← mul_sum] at f
  let m : ℤ := c*((n:ℤ)^2-3*n+2)-6*∑ i, z i * w i
  have r : 12*((n:ℚ)*∑ i : ZMod n, a ((c:ZMod n)*i)*a i) = (m:ℚ) := by
    unfold m
    push_cast
    linear_combination (c:ℚ)*A1 - 6*f
  refine ⟨m,?_,?_⟩
  · rw [zm,Int.cast_one]
    simp only [one_mul]
    exact r
  · have eq : 2*(c*m-(c^2+1)) =
        (n:ℤ)*((c^2+1)*(n-3)-12*∑ i, (z i)^2) := by
      apply Int.cast_injective (α:=ℚ)
      push_cast
      linear_combination ((c:ℚ)^2+1)*A1 - 12*(n:ℚ)*g - 2*(c:ℚ)*r
    have ev : 2 ∣ c^2+1 := by
      obtain ⟨t,ht⟩ := odd
      exact ⟨2*t^2+2*t+1,by rw [ht];ring⟩
    obtain ⟨b,hb⟩ := ev
    refine ⟨b*(n-3)-6*∑ i, (z i)^2,?_⟩
    rw [hb] at eq ⊢
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    rw [eq]
    ring

end FirstPrimes.DedekindMod
