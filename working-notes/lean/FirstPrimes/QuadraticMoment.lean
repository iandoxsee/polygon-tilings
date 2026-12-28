import FirstPrimes.Centered

namespace FirstPrimes.Centered
open FirstPrimes.DirectMove FirstPrimes.LeafParity Finset

theorem moment_repeat (g v : ℕ) (hg : 0 < g) (hv : 0 < v) (c : ℤ) :
    moment (g*v) (g*c) = g^2*moment v c := by
  have gv : (0:ℚ) < g := by exact_mod_cast hg
  have vv : (0:ℚ) < v := by exact_mod_cast hv
  let F (i : ℕ) := P (c*(i/(v:ℚ)))
  have eq (i : ℕ) : P ((↑((g:ℤ)*c):ℚ)*(i/(↑(g*v:ℕ):ℚ))) = F i := by
    unfold F
    push_cast
    congr 1
    field_simp
  have blocks (n : ℕ) : ∑ i ∈ range (n*v), F i = n*∑ i ∈ range v, F i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
      congr 1
      apply sum_congr rfl
      intro i _
      unfold F
      rw [← pm (c*(i/(v:ℚ))) (c*n)]
      push_cast
      congr 1
      field_simp
      ring
  unfold moment
  simp_rw [eq]
  rw [blocks,Nat.cast_mul]
  unfold F
  ring

theorem fraction (v : ℕ) [NeZero v] (c : ℤ) (i : ZMod v) :
    Int.fract (c*(i.val/(v:ℚ))) = (((c:ZMod v)*i).val:ℚ)/v := by
  have hv : (0:ℚ) < v := by exact_mod_cast NeZero.pos v
  have ht := Int.emod_add_mul_ediv (c*i.val) v
  rw [← ZMod.val_intCast,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] at ht
  refine Int.fract_eq_iff.mpr ⟨by positivity,(div_lt_iff₀ hv).mpr ?_,(c*i.val)/v,?_⟩
  · rw [one_mul];exact_mod_cast ((c:ZMod v)*i).val_lt
  · have e := congrArg (fun z : ℤ => (z:ℚ)) ht
    push_cast at e
    field_simp
    linarith

theorem unit_moment (v : ℕ) [NeZero v] (c : ℤ) (hc : IsUnit (c:ZMod v)) :
    moment v c = moment v 1 := by
  unfold moment
  rw [← sum_val v,← sum_val v]
  congr 1
  refine Fintype.sum_equiv (Units.mulLeft hc.unit) _ _ ?_
  intro i
  change P ((c:ℚ)*(i.val/v)) = P (((1:ℤ):ℚ)*(((c:ZMod v)*i).val/v))
  unfold P
  rw [fraction v c i,fraction v 1,Int.cast_one,one_mul]

theorem moment_one (v : ℕ) (hv : 0 < v) :
    6 * moment v 1 = (v:ℚ)^2-1 := by
  have vp : (0:ℚ) < v := by exact_mod_cast hv
  have aux (n : ℕ) : 6*(v:ℚ)^2*(∑ i ∈ range n, (i/(v:ℚ))*(1-i/v)) =
      (n:ℚ)*(n-1)*(3*v-2*n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
      field_simp
      ring
  have e (i : ℕ) (hi : i ∈ range v) :
      P (((1:ℤ):ℚ)*(i/v)) = (i/(v:ℚ))*(1-i/v) := by
    have lt : i/(v:ℚ) < 1 := by rw [div_lt_iff₀ vp,one_mul];exact_mod_cast mem_range.mp hi
    rw [P,Int.cast_one,one_mul, Int.fract_eq_self.mpr ⟨by positivity,lt⟩]
  rw [moment,sum_congr rfl e]
  apply mul_left_cancel₀ vp.ne'
  linear_combination aux v

theorem moment_gcd (v : ℕ) (hv : 0 < v) (c : ℤ) :
    6 * moment v c = (v:ℚ)^2 - (v.gcd c.natAbs : ℚ)^2 := by
  let g := v.gcd c.natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hv
  have gc := (Int.natCast_dvd.mpr (Nat.gcd_dvd_right v c.natAbs))
  obtain ⟨b,hb⟩ := gc
  change c = (g : ℤ)*b at hb
  obtain ⟨w,hw⟩ := Nat.gcd_dvd_left v c.natAbs
  change v = g*w at hw
  have wp : 0 < w := Nat.pos_of_mul_pos_left (hw ▸ hv : 0 < g*w)
  letI : NeZero w := ⟨wp.ne'⟩
  have co := Nat.coprime_div_gcd_div_gcd hg
  change (v/g).Coprime (c.natAbs/g) at co
  rw [hw,hb,Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_div_cancel_left _ hg,
    Nat.mul_div_cancel_left _ hg] at co
  change 6*moment v c = (v:ℚ)^2 - (g:ℚ)^2
  rw [hw,hb,moment_repeat _ _ hg wp,unit_moment w b (unit_cast co.symm),Nat.cast_mul]
  linear_combination (g:ℚ)^2 * moment_one w wp

theorem exact_four (v : ℕ) [NeZero v] (odd : Odd v) (c d : ℤ) :
    24*(delta v c d + delta v d c + delta v (c-d) d - delta v (c-d) c) =
    2*(v.gcd (c-d).natAbs : ℚ)^2 - (v.gcd c.natAbs : ℚ)^2 - (v.gcd d.natAbs : ℚ)^2 := by
  have cop : Nat.Coprime 2 v := Nat.prime_two.coprime_iff_not_dvd.mpr
    (by obtain ⟨q,hq⟩ := odd;omega)
  have e (x : ℤ) : 6*moment v (2*x) = (v:ℚ)^2 - (v.gcd x.natAbs : ℚ)^2 := by
    rw [moment_gcd v (NeZero.pos v),Int.natAbs_mul,show (2:ℤ).natAbs=2 by decide,
      Nat.gcd_comm v, cop.gcd_mul_left_cancel, Nat.gcd_comm]
  have m := moment_gcd v (NeZero.pos v)
  linear_combination 6*sum_point v odd c d + 2*m c + 2*m d - e c - e d - 2*m (c-d)

end FirstPrimes.Centered
