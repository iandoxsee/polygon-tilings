import FirstPrimes.PeriodExamples

namespace FirstPrimes.DoubleCorr
open FirstPrimes.LeafParity FirstPrimes.DirectMove FirstPrimes.PeriodBridge
open FirstPrimes.TripleLift Finset

variable {n : ℕ} [NeZero n]

def H (x : ZMod n) : ℤ := ((2*x).val:ℤ) - x.val

def B (n : ℕ) [NeZero n] (u : ZMod n) :=
  ∑ x : ZMod n with 2*x.val < n, H x * H (u*x)

omit [NeZero n] in
theorem two (o : Odd n) : IsUnit (2:ZMod n) := by
  rw [← Nat.cast_ofNat,ZMod.isUnit_iff_coprime]
  exact Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨m,hm⟩ := o;omega)

theorem displacement (o : Odd n) (x : ZMod n) : (H x : ℚ) = n*(a (2*x)-a x) := by
  by_cases h : x=0
  · simp [h,H]
  have nz : 2*x ≠ 0 := mt (two o).mul_right_eq_zero.mp h
  have p : (0:ℚ) < n := by exact_mod_cast NeZero.pos n
  rw [H,eval nz,eval h]
  push_cast
  field_simp
  ring

theorem negative (o : Odd n) (x : ZMod n) : H (-x) = -H x := by
  apply Int.cast_injective (α:=ℚ)
  rw [Int.cast_neg,displacement o,displacement o,mul_neg,LeafParity.neg,LeafParity.neg]
  ring

theorem pair (o : Odd n) (u : ZMod n) : (∑ x : ZMod n, H x * H (u*x)) = 2*B n u := by
  let f (x : ZMod n) := if 2*x.val < n then H x * H (u*x) else 0
  have e (x : ZMod n) : H x * H (u*x) = f x + f (-x) := by
    by_cases h : x = 0
    · simp [f,h,H]
    letI : NeZero x := ⟨h⟩
    have v := ZMod.val_neg_of_ne_zero (a:=x)
    obtain ⟨t,ht⟩ := o
    unfold f
    rw [mul_neg,negative ⟨t,ht⟩,negative ⟨t,ht⟩,neg_mul_neg]
    split_ifs <;> omega
  rw [B,sum_filter,two_mul,sum_congr rfl (fun x _ => e x),sum_add_distrib,show (∑ x, f (-x)) = ∑ x, f x from Equiv.sum_comp (Equiv.neg _) f]

theorem unroll (m : ℕ) : ded m n = ∑ x : ZMod n, a x * a ((m:ZMod n)*x) := by
  have p : (0:ℚ) < n := by exact_mod_cast NeZero.pos n
  rw [ded,symmetry,zm,Int.cast_one,Int.cast_natCast,mul_div_cancel_left₀ _ p.ne']
  simp only [one_mul,a]

theorem second (o : Odd n) (m : ℕ) :
    12*(n:ℚ)^2*(ded m n - 2*ded (↑(2*m:ℕ)) n + ded (↑(4*m:ℕ)) n) =
      -24*(B n (2*m):ℚ) := by
  let f (x : ZMod n) := a x * a ((m:ZMod n)*x)
  let g (x : ZMod n) := a x * a (2*(m:ZMod n)*x)
  let h (x : ZMod n) := a x * a (4*(m:ZMod n)*x)
  have point (x : ZMod n) :
      (H x:ℚ)*H (2*(m:ZMod n)*x) = (n:ℚ)^2*(g (2*x)-f (2*x)-h x+g x) := by
    rw [displacement o,displacement o]
    unfold f g h
    rw [show (2:ZMod n)*(2*(m:ZMod n)*x) = 4*(m:ZMod n)*x by ring,
      show (m:ZMod n)*(2*x)=2*(m:ZMod n)*x by ring,show (2:ZMod n)*m*(2*x)=4*(m:ZMod n)*x by ring]
    ring
  have sub (F : ZMod n → ℚ) : (∑ x : ZMod n, F (2*x)) = ∑ x, F x :=
    Fintype.sum_equiv (Units.mulLeft (two o).unit) _ _ (fun _ => rfl)
  have e := sum_congr (s₁:=univ) rfl (fun x _ => point x)
  simp only [← Int.cast_mul,← Int.cast_sum,pair o,
    ← mul_sum,sum_add_distrib,sum_sub_distrib,sub] at e
  rw [Int.cast_mul,Int.cast_ofNat] at e
  rw [unroll,unroll,unroll]
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  unfold f g h at e
  linear_combination 12*e

end FirstPrimes.DoubleCorr
