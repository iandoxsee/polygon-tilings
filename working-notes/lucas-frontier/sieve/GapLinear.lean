import GapBridge

/-! The linear case without any local or polynomial hypotheses. -/
noncomputable section
open NumberField Finset Polynomial
open scoped Classical
namespace FirstPrimes.HeightGap
variable {K : Type*} [Field K] [NumberField K] {m a : ℤ} {z c y : K}

def lin (c y : K) (b : Bool) : K := c - (if b then y else -y)

omit [NumberField K] in
theorem lin_eq (hc : c^2 = (m:K)) (hy : y^2 = (m:K)+(a:K)*z) :
    lin c y true * lin c y false = -((a:K)*z) := by
  simp only [lin,if_true,Bool.false_eq_true,if_false,sub_neg_eq_add]
  rw [mul_comm, ←sq_sub_sq,hc,hy]
  ring

omit [NumberField K] in
theorem lin_sum : lin c y true + lin c y false = 2*c := by
  simp only [lin,if_true,Bool.false_eq_true,if_false,sub_neg_eq_add]
  ring

theorem lin_finite (hc : c^2 = (m:K)) (hy : y^2 = (m:K)+(a:K)*z) (v : FinitePlace K) :
    ∃ j, ∀ b, Ordinary (v (lin c y b)) (v (2*c)) (v z) 0 0 1 1 j b := by
  have hq : v (2*c) ≤ 1 := by
    rw [map_mul]
    exact mul_le_one₀ (by simpa using fin_int v 2) (fpos v c) (c_unit v hc)
  have hbig : ∀ b, v (lin c y b)^2 ≤ max (v z) 1 := by
    intro b
    have ht : 1 ≤ max (v z) 1 := le_max_right _ _
    have hs : v (lin c y b) ≤ max (v c) (v y) :=
      fsub v (le_max_left _ _) (by rw [fsign];exact le_max_right _ _)
    rcases le_max_iff.mp hs with hs|hs
    · exact (pow_le_pow_left₀ (fpos v _) hs 2).trans (((by rw [← map_pow,hc];exact fin_int v _) : v c^2 ≤ 1).trans ht)
    apply (pow_le_pow_left₀ (fpos v _) hs 2).trans
    rw [← map_pow,hy]
    apply fadd v ((fin_int v _).trans ht)
    rw [map_mul]
    exact (mul_le_of_le_one_left (fpos v _) (fin_int v _)).trans (le_max_left _ _)
  have hsum : v (2*c) ≤ max (v (lin c y true)) (v (lin c y false)) := by
    rw [← lin_sum (y := y)]
    exact fin_ultra v _ _
  have hp : v (lin c y true)*v (lin c y false) ≤ v z := by
    rw [← map_mul,lin_eq hc hy,fneg,map_mul]
    exact mul_le_of_le_one_left (fpos v _) (fin_int v _)
  have hx : ∃ j, v (lin c y j)*v (2*c) ≤ v z := by
    rcases le_max_iff.mp hsum with hs|hs
    · rw [mul_comm] at hp
      exact ⟨false,(mul_le_mul_of_nonneg_left hs (fpos v _)).trans hp⟩
    exact ⟨true,(mul_le_mul_of_nonneg_left hs (fpos v _)).trans hp⟩
  obtain ⟨j,hj⟩ := hx
  refine ⟨j,fun b => ⟨?_,?_⟩⟩
  · simp only [pow_one,Real.rpow_zero,one_pow,one_mul,zero_mul,zero_add]
    apply le_trans _ (hbig b)
    exact pow_le_pow_left₀ (mul_nonneg (fpos v _) (fpos v _))
      (mul_le_of_le_one_right (fpos v _) hq) _
  intro _ hb
  subst b
  simpa using hj

def box (m a : ℤ) : ℝ := max |(m:ℝ)| |(a:ℝ)|

theorem box_pos (hm : m ≠ 0) (a : ℤ) : 0 < box m a :=
  (abs_pos.mpr (Int.cast_ne_zero.mpr hm)).trans_le (le_max_left _ _)

theorem box_pow {L : ℝ} (hL : 0 < L) : (2:ℝ)^(3 + Real.logb 2 L) = 8*L := by
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_logb (by norm_num) (by norm_num) hL]
  norm_num

theorem lin_growth {L x u v w : ℝ} (hl : 0 ≤ L) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (h₁ : u^2 ≤ L) (h₂ : v^2 ≤ L+L*x) (h₃ : w ≤ u+v) :
    (w*(2*u))^2 ≤ (8*L)^2 * max x 1 := by
  let T := max x 1
  have ht : L ≤ L*T := le_mul_of_one_le_right hl (le_max_right _ _)
  have h₄ : v^2 ≤ 2*(L*T) := by
    linarith [mul_le_mul_of_nonneg_left (show x ≤ T from le_max_left _ _) hl]
  have h₅ : w^2 ≤ 6*(L*T) := by nlinarith [sq_nonneg (u-v)]
  rw [mul_pow,mul_pow]
  apply (mul_le_mul h₅ (mul_le_mul_of_nonneg_left h₁ (sq_nonneg (2:ℝ)))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ((sq_nonneg w).trans h₅)).trans
  change 6*(L*T)*(2^2*L) ≤ (8*L)^2 * T
  have hT : 0 ≤ T := zero_le_one.trans (le_max_right _ _)
  nlinarith [mul_nonneg (sq_nonneg L) hT]


omit [NumberField K] in
theorem lin_infinite (hm : m ≠ 0) (hc : c^2 = (m:K)) (hy : y^2 = (m:K)+(a:K)*z) :
    AtInfinity (lin c y) (2*c) z (3+Real.logb 2 (box m a)) 0 1 1 := by
  intro v
  let L := box m a
  have hL : 0 < L := box_pos hm a
  have hm' : v (m:K) ≤ L := by rw [inf_int];exact le_max_left _ _
  have ha' : v (a:K) ≤ L := by rw [inf_int];exact le_max_right _ _
  have h₁ : v c ^ 2 ≤ L := by rw [← map_pow,hc];exact hm'
  have h₂ : v y ^ 2 ≤ L+L*v z := by
    rw [←map_pow,hy]
    apply (show v ((m:K)+(a:K)*z) ≤ v (m:K)+v ((a:K)*z) from v.1.add_le _ _).trans
    rw [map_mul]
    exact add_le_add hm' (mul_le_mul_of_nonneg_right ha' (v.1.nonneg z))
  have h₃ (b : Bool) : v (lin c y b) ≤ v c+v y := by
    unfold lin
    rw [sub_eq_add_neg]
    apply (show v (c + -(if b then y else -y)) ≤ v c + v (-(if b then y else -y))
      from v.1.add_le _ _).trans
    have hneg (x : K) : v (-x) = v x := v.1.map_neg _
    cases b <;> simp [hneg]
  have hq : v (2*c) = 2*v c := by
    have he : v (2:K) = 2 := by simpa using inf_int v 2
    rw [map_mul,he]
  have hs : v (2*c) ≤ 2 * max (v (lin c y true)) (v (lin c y false)) := by
    rw [← lin_sum (y := y)]
    apply (show v (lin c y true + lin c y false) ≤
      v (lin c y true)+v (lin c y false) from v.1.add_le _ _).trans
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have hp : v (lin c y true)*v (lin c y false) ≤ L * v z := by
    have hneg (x : K) : v (-x) = v x := v.1.map_neg _
    rw [← map_mul,lin_eq hc hy,hneg,map_mul]
    exact mul_le_mul_of_nonneg_right ha' (v.1.nonneg _)
  have hx : ∃ j, v (lin c y j)*v (2*c) ≤ 8*L*v z := by
    have h0 := mul_nonneg hL.le (show 0 ≤ v z from v.1.nonneg _)
    rcases le_total (v (lin c y true)) (v (lin c y false)) with h|h
    · rw [max_eq_right h] at hs
      exact ⟨true,by linarith only [hp,h0,mul_le_mul_of_nonneg_left hs (show 0 ≤ v (lin c y true) from v.1.nonneg _)]⟩
    rw [max_eq_left h] at hs
    exact ⟨false,by linarith only [hp,h0,mul_le_mul_of_nonneg_left hs (show 0 ≤ v (lin c y false) from v.1.nonneg _)]⟩
  obtain ⟨j,hj⟩ := hx
  refine ⟨j,fun b _ => ⟨?_,?_⟩⟩
  · simp only [pow_one,box_pow (box_pos hm a),hq,zero_mul,zero_add]
    exact lin_growth hL.le (v.1.nonneg _) (v.1.nonneg _) (v.1.nonneg _) h₁ h₂ (h₃ b)
  intro _ hb
  subst b
  simp only [pow_one,box_pow (box_pos hm a),zero_add]
  exact hj

/-- Every degree-one square imposes this height restriction. No sign,
order, local estimates or auxiliary polynomial are assumed. -/
theorem linear_height (hz : z ≠ 0) (hm : m ≠ 0) (ha : a ≠ 0)
    (hc : c^2 = (m:K)) (hy : y^2 = (m:K)+(a:K)*z) :
    height z * gap z ≤ 3 + Real.logb 2 (box m a) := by
  have hq : 2*c ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    intro h
    apply (show (m:K) ≠ 0 from Int.cast_ne_zero.mpr hm)
    rw [← hc,h];norm_num
  have hne : ∀ b, lin c y b ≠ 0 := by
    have h : lin c y true * lin c y false ≠ 0 := by
      rw [lin_eq hc hy]
      exact neg_ne_zero.mpr (mul_ne_zero (Int.cast_ne_zero.mpr ha) hz)
    intro b
    cases b
    · exact right_ne_zero_of_mul h
    exact left_ne_zero_of_mul h
  obtain ⟨j,hj⟩ := normalized hz hq (lin_infinite hm hc hy) (lin_finite hc hy)
  have hsep : Separated z (gap z) := by
    rcases (height_nonneg z).eq_or_lt with he|ht
    · intro S _
      rw [←he,zero_mul]
      exact abs_nonneg _
    exact gap_separated ht
  obtain ⟨b,hb⟩ := heavy hz hsep j
  have h := approximation hz hq (hne b) (by positivity) hb (hj b (hne b))
  norm_num at h
  linarith only [h]

end FirstPrimes.HeightGap
end
