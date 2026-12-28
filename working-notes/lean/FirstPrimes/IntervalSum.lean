import FirstPrimes.NormalizePair

namespace FirstPrimes.IntervalSum
open FirstPrimes.SawMove FirstPrimes.Centered FirstPrimes.TripleLift Finset

def window (v i : ℕ) := v < 6*i ∧ 2*i < v
instance (v i : ℕ) : Decidable (window v i) := by unfold window; infer_instance

def val (v : ℕ) (x : ℤ) (i : ℕ) : ℚ := A (x * (i/(v:ℚ)))
def strip (v : ℕ) (x : ℤ) (i : ℕ) : ℚ := if window v i then val v x i else 0

theorem unique (x t : ℚ) (n : ℤ) (eq : x-t = n)
    (h : Int.fract x ≠ 1/2) (lo : -1/2 < t) (hi : t < 1/2) : u x = t := by
  obtain ⟨a,b,⟨m,hm⟩,_⟩ := centered x h
  have e : -1 < (↑(n-m):ℚ) ∧ (↑(n-m):ℚ) < 1 := by push_cast;constructor <;> linarith
  have d : -1 < n-m ∧ n-m < 1 := by exact_mod_cast e
  rw [show n=m by omega] at eq
  linarith

theorem mask (v i : ℕ) (odd : Odd v) (lt : i < v) :
    3*u (i/(v:ℚ))-u (3*(i/(v:ℚ))) =
      (if window v i then 1 else 0) - (if window v (v-i) then 1 else 0) := by
  have h1 := half v odd 1 i
  have h3 := half v odd 3 i
  norm_num at h1 h3
  have pos : (0:ℚ) < v := by exact_mod_cast (show 0 < v by omega)
  have low : (0:ℚ) ≤ i/v := by positivity
  have top : (i:ℚ)/v < 1 := (div_lt_iff₀ pos).mpr (by rw [one_mul];exact_mod_cast lt)
  obtain ⟨m,hm⟩ := odd
  unfold window
  rcases lt_or_ge (6*i) v with a|a
  · have l : 6*((i:ℚ)/v) < 1 := by rw [← mul_div_assoc,div_lt_iff₀ pos,one_mul];exact_mod_cast a
    rw [unique _ (i/(v:ℚ)) 0 (by simp) h1 (by linarith) (by linarith),
        unique _ (3*(i/(v:ℚ))) 0 (by simp) h3 (by linarith) (by linarith),if_neg (by omega),if_neg (by omega)]
    ring
  have a' : 1 < 6*((i:ℚ)/v) := by
    rw [← mul_div_assoc,lt_div_iff₀ pos,one_mul]; exact_mod_cast (show v < 6*i by omega)
  rcases lt_or_ge (2*i) v with b|b
  · have l : 2*((i:ℚ)/v) < 1 := by rw [← mul_div_assoc,div_lt_iff₀ pos,one_mul];exact_mod_cast b
    rw [unique _ (i/(v:ℚ)) 0 (by simp) h1 (by linarith) (by linarith),
        unique _ (3*(i/(v:ℚ))-1) 1 (by simp) h3 (by linarith) (by linarith),
        if_pos (by omega),if_neg (by omega)]
    ring
  have b' : 1 < 2*((i:ℚ)/v) := by
    rw [← mul_div_assoc,lt_div_iff₀ pos,one_mul]; exact_mod_cast (show v < 2*i by omega)
  rw [unique _ (i/(v:ℚ)-1) 1 (by simp) h1 (by linarith) (by linarith),if_neg (by omega)]
  rcases lt_or_ge (6*i) (5*v) with c|c
  · have l : 6*((i:ℚ)/v) < 5 := by rw [← mul_div_assoc,div_lt_iff₀ pos];exact_mod_cast c
    rw [unique _ (3*(i/(v:ℚ))-2) 2 (by norm_num) h3 (by linarith) (by linarith),if_pos (by omega)]
    ring
  have l : 5 < 6*((i:ℚ)/v) := by
    rw [← mul_div_assoc,lt_div_iff₀ pos];exact_mod_cast (show 5*v < 6*i by omega)
  rw [unique _ (3*(i/(v:ℚ))-3) 3 (by norm_num) h3 (by linarith) (by linarith),if_neg (by omega)]
  ring

theorem negative (x : ℚ) : A (-x) = -A x := by
  have h : Int.fract (-x) = Int.fract (-Int.fract x) :=
    Int.fract_eq_fract.mpr ⟨-⌊x⌋,by push_cast; linarith [Int.floor_add_fract x]⟩
  unfold A
  rw [h]
  by_cases z : Int.fract x = 0
  · simp [z]
  have l := (Int.fract_nonneg x).lt_of_ne (Ne.symm z)
  have b := Int.fract_lt_one x
  rw [← Int.fract_add_one (-Int.fract x), Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩,
      if_neg (by linarith : -Int.fract x+1 ≠ 0),if_neg z]
  ring

theorem reflect (v i : ℕ) (x : ℤ) (lt : i < v) : val v x (v-i) = -val v x i := by
  have hv : (0:ℚ) < v := by exact_mod_cast (show 0 < v by omega)
  unfold val
  rw [Nat.cast_sub lt.le,show x*((v-(i:ℚ))/v) = -(x*(i/(v:ℚ)))+x by field_simp;ring,
    periodic,negative]

theorem single (v : ℕ) (odd : Odd v) (x : ℤ) :
    delta v x 3 - 3*delta v x 1 = 2*v*∑ i ∈ range v, strip v x i := by
  have eq (i : ℕ) (hi : i ∈ range v) :
      val v x i * (3*u (i/(v:ℚ))-u (3*(i/(v:ℚ)))) = strip v x i + strip v x (v-i) := by
    rw [mask v i odd (mem_range.mp hi),strip,strip,reflect _ _ _ (mem_range.mp hi)]
    split_ifs <;> ring
  have e := sum_congr rfl eq
  have hz : strip v x 0 = 0 := by simp [strip,window]
  have hv : strip v x v = 0 := by simp [strip,window];omega
  have reflection : ∑ i ∈ range v, strip v x (v-i) = ∑ i ∈ range v, strip v x i := by
    have g := sum_range_reflect (strip v x) (v+1)
    simp only [Nat.add_sub_cancel, sum_range_succ, tsub_self,hz,hv,add_zero] at g
    exact g
  rw [sum_add_distrib,reflection] at e
  simp only [val,u,mul_sub] at e
  unfold delta D
  simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_one,one_mul,mul_assoc]
  simp only [mul_left_comm (A _) (3:ℚ), sum_sub_distrib,← mul_sum] at e
  linear_combination (v:ℚ)*e

end FirstPrimes.IntervalSum
