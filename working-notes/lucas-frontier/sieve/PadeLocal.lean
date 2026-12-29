import PadeIndex
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Real.Basic

/-! A single local bound for every real-valued absolute value on the
coefficient field. The subexponential loss in the square of the index
is explicit. The argument uses no completeness assumption. -/

namespace FirstPrimes.PadeDet
open Polynomial Finset
noncomputable section

variable {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)

omit [CharZero K] in
theorem sum_le (s : Finset ℕ) (f : ℕ → K) : v (∑ j ∈ s, f j) ≤ ∑ j ∈ s, v (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact (v.add_le _ _).trans (add_le_add_left ih _)

def cost (n : ℕ) (U : ℚ) := (n+1:ℝ) * (4^n * (U:ℝ) / v 4 ^ n)

theorem coeff_local (q U : ℚ) (n : ℕ) (hi : Whole (4^n*q)) (h : |q| ≤ U) :
    v (Rat.castHom K q) ≤ 4^n * (U:ℝ) / v 4 ^ n := by
  obtain ⟨z,hz⟩ := hi
  have h4 := v.pos (show (4:K) ≠ 0 by norm_num)
  apply (le_div_iff₀ (pow_pos h4 n)).mpr
  rw [mul_comm,← v.map_pow,← map_mul]
  have he : (4:K)^n * Rat.castHom K q = z := by
    have := congrArg (Rat.castHom K) hz
    simpa using this.symm
  rw [he,← v.apply_natAbs_eq z]
  apply (v.apply_nat_le_self _).trans
  have b : (↑|z|:ℚ) ≤ 4^n * U := by
    rw [Int.cast_abs,hz,abs_mul,abs_of_nonneg (show (0:ℚ) ≤ 4^n by positivity)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [Int.cast_natAbs]
  have := Rat.cast_le (K:=ℝ) |>.mpr b
  push_cast at this
  simpa using this

theorem value_local (x : K) (hx : v x ≤ 1) {P : ℚ[X]} {n : ℕ} {U : ℚ}
    (h : Controlled P n U) : v (value x P) ≤ cost v n U := by
  let W := (4:ℝ)^n * (U:ℝ) / v 4 ^ n
  have bound (j : ℕ) : v (Rat.castHom K (P.coeff j) * x^j) ≤ W := by
    rw [map_mul,v.map_pow]
    exact (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ (v.nonneg _) hx)).trans
      (coeff_local v _ _ _ (h.2 j).1 (h.2 j).2)
  have hn := (v.nonneg _).trans (bound 0)
  rw [value,eval₂_eq_sum_range]
  apply (sum_le v _ _).trans
  apply (sum_le_card_nsmul _ _ W (fun j _ => bound j)).trans
  rw [card_range,nsmul_eq_mul,Nat.cast_succ]
  exact mul_le_mul_of_nonneg_right (add_le_add_right (Nat.cast_le.mpr h.1) _) hn

omit [CharZero K] in
theorem geometric_eq (x : K) (N : ℕ) :
    (∑ j ∈ range (N+1), x^j)*(1-x) = 1 - x^(N+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,add_mul,ih,pow_succ x (N+1)]
    ring

/-- Choose between y and -y by looking only at G. -/
theorem choose_sign (x y g : K) (N : ℕ) (hx : v x ≤ 1/4)
    (hy : y^2 = ∑ j ∈ range (N+1), x^j) :
    ∃ z, (z = y ∨ z = -y) ∧ z^2 = y^2 ∧ v 2 / 4 ≤ v (g+z) := by
  have h : 1/2 ≤ v y := by
    have eq := geometric_eq x N
    rw [← hy] at eq
    have h1 := v.le_sub 1 (x^(N+1))
    rw [← eq,map_mul,v.map_pow,v.map_pow,v.map_one] at h1
    have h2 := v.sub_le_add 1 x
    rw [v.map_one] at h2
    have h3 := pow_le_of_le_one (v.nonneg x) (by linarith : v x ≤ 1) (Nat.succ_ne_zero N)
    by_contra! bad
    have h4 : v y ^2 ≤ 1/4 := by
      simpa only [show (1/2:ℝ)^2 = 1/4 by norm_num] using (pow_le_pow_left₀ (v.nonneg y) bad.le 2)
    have h5 := mul_le_mul h4 (show v (1-x) ≤ 5/4 by linarith) (v.nonneg _) (by norm_num)
    change v x ^ (N+1) ≤ v x at h3
    linarith only [h1,h3,hx,h5]
  have tri := v.sub_le_add (g+y) (g+ -y)
  rw [show g+y-(g+ -y)=2*y by ring,map_mul] at tri
  have h2 := mul_le_mul_of_nonneg_left h (v.nonneg 2)
  by_cases big : v 2 /4 ≤ v (g+y)
  · exact ⟨y,Or.inl rfl,rfl,big⟩
  · exact ⟨-y,Or.inr rfl,by ring,by linarith⟩

def loss (N a b : ℕ) : ℝ :=
  cost v (2*N) (spanBound N * height a b) +
    cost v N (height a b) * cost v (2*N) (spanBound N) / (v 2 / 4)

/-- The sign test depends solely on x, y and N, so applies to both pairs. -/
theorem local_error (x y : K) (N a b t : ℕ) (hab : b ≤ a) (ha : a ≤ N)
    (ht : t ≤ a+b+1) (hn : t ≤ N+1) (hx : v x ≤ 1/4)
    (hy : y^2 = ∑ j ∈ range (N+1), x^j)
    (hden : v 2 / 4 ≤ v (value x (G N)+y)) :
    v (error a b x y) ≤ v x ^ t * loss v N a b := by
  have h1 : v x ≤ 1 := by linarith
  obtain ⟨S,hs,sc⟩ := sqrt_tail N
  obtain ⟨R,hr,rc⟩ := residual_tail a b N t hab ha ht hn
  have eq := multiplied_error N a b t x y (by rw [geometric_value]; exact hy) hn hs hr
  have vb : v (denominator a b x) ≤ cost v N (height a b) := by
    unfold denominator
    rw [← integer_value]
    exact value_local v x h1 (cast_control _ _ _ _
      ((integer_degree _ _).2.trans (hab.trans ha)) (fun i => (integer_height _ _ hab i).2))
  have vs := value_local v x h1 sc
  have vr := value_local v x h1 rc
  have hd : 0 < v 2 / 4 := div_pos (v.pos (by norm_num)) (by norm_num)
  let D := value x (G N)+y
  let W := cost v N (height a b) * cost v (2*N) (spanBound N)
  have vW := mul_nonneg ((v.nonneg _).trans vb) ((v.nonneg _).trans vs)
  have vert : v (denominator a b x * x^(N+1-t) * value x S) ≤ W := by
    rw [map_mul,map_mul,v.map_pow]
    exact mul_le_mul ((mul_le_of_le_one_right (v.nonneg _)
      (pow_le_one₀ (v.nonneg _) h1)).trans vb) vs (v.nonneg _) ((v.nonneg _).trans vb)
  have top : W ≤ W / (v 2/4) * v D := by
    apply (div_le_iff₀ (hd.trans_le hden)).mp
    exact div_le_div_of_nonneg_left vW hd hden
  apply (mul_le_mul_iff_left₀ (hd.trans_le hden)).mp
  rw [← map_mul,eq,map_mul,v.map_pow,mul_assoc (v x ^ t)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (v.nonneg _) _)
  apply (v.add_le _ _).trans
  rw [loss,add_mul,map_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right vr (v.nonneg _)) (vert.trans top)

/-- Simultaneous smallness at the same sign, for any absolute value.
For nonzero x, the two errors cannot both be zero. -/
theorem simultaneous (p : ℕ) (hp : 5 ≤ p) (x y : K)
    (hx : v x ≤ 1/4) (nz : x ≠ 0) (hy : y^2 = ∑ j ∈ range p, x^j) :
    let N := p-1
    let b := N/4
    let a := N/2+b
    let t := a+b-1
    ∃ z, (z = y ∨ z = -y) ∧
      v (error a b x z) ≤ v x ^ t * loss v N a b ∧
      v (error (a-1) (b-1) x z) ≤ v x ^ t * loss v N (a-1) (b-1) ∧
      (error a b x z ≠ 0 ∨ error (a-1) (b-1) x z ≠ 0) := by
  let N := p-1
  have e : y^2 = ∑ j ∈ range (N+1), x^j := by rw [show N+1=p by unfold N;omega,hy]
  obtain ⟨z,hz,hz',hd⟩ := choose_sign v x y (value x (G N)) N hx e
  refine ⟨z,hz,?_,?_,(indices p hp x z nz).2⟩
  all_goals apply local_error v x z _ _ _ _ _ _ _ _ hx (hz'.trans e) hd <;> omega

end
end FirstPrimes.PadeDet
#print axioms FirstPrimes.PadeDet.value_local
#print axioms FirstPrimes.PadeDet.choose_sign
#print axioms FirstPrimes.PadeDet.local_error
#print axioms FirstPrimes.PadeDet.simultaneous
