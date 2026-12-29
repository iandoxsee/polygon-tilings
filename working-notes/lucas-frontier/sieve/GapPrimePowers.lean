import GapHomogeneous

/-! The exponent and geometric length may differ. This gives a single
exclusion for every higher prime power and twice every odd prime power. -/
noncomputable section
open NumberField Finset
open scoped Classical
namespace FirstPrimes.HeightGap

variable {K : Type*} [Field K] [NumberField K] {z a b : K} {n m : ℕ}

theorem variable_power_nonsquare (hz : z ≠ 0) (hn : 2 ≤ n) (hm : 0 < m)
    (h : 3*((n:ℝ)-1) < m * (height z * gap z^2)) (sign : Bool) :
    ¬ IsSquare (∑ i ∈ range n, signedPower z m sign ^ i) := by
  apply geometric_nonsquare (signed_ne hz m sign) hn
  rwa [height_power hz hm,gap_power hz hm,mul_assoc]

def sumFactor {R : Type*} [CommRing R] (a b : R) (n m : ℕ) (sign : Bool) :=
  ∑ i ∈ range n, (if sign then b^m else -(b^m))^i * (a^m)^(n-1-i)

omit [NumberField K] in
theorem sumFactor_eq (ha : a ≠ 0) (b : K) (n m : ℕ) (sign : Bool) :
    sumFactor a b n m sign =
      (∑ i ∈ range n, signedPower (b/a) m sign ^ i) * a^(m*(n-1)) := by
  have he : signedPower (b/a) m sign = (if sign then b^m else -(b^m))/a^m := by
    cases sign <;> simp [signedPower,div_pow,neg_div]
  rw [he,pow_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  have hle : i ≤ n-1 := by have := mem_range.mp hi;omega
  rw [div_pow]
  conv_rhs => rhs;rw [← Nat.sub_add_cancel hle,pow_add]
  rw [← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ (pow_ne_zero i (pow_ne_zero m ha))]

theorem sumFactor_nonsquare (ha : a ≠ 0) (hb : b ≠ 0) (hn : 2 ≤ n) (hm : 0 < m)
    (he : Even (m*(n-1)))
    (h : 3*((n:ℝ)-1) < m * (height (b/a) * gap (b/a)^2)) (sign : Bool) :
    ¬ IsSquare (sumFactor a b n m sign) := by
  intro hs
  have hd := hs.div (he.isSquare_pow a)
  rw [sumFactor_eq ha, mul_div_cancel_right₀ _ (pow_ne_zero _ ha)] at hd
  exact variable_power_nonsquare (div_ne_zero hb ha) hn hm h sign hd

theorem higher_power_nonsquare (ha : a ≠ 0) (hb : b ≠ 0)
    (h : 3 ≤ height (b/a) * gap (b/a)^2)
    (hn : 2 ≤ n) (j : ℕ) (sign : Bool) :
    ¬ IsSquare (sumFactor a b n (n^(j+1)) sign) := by
  have hp : 0 < n := by omega
  have hle : n ≤ n^(j+1) := by
    simpa using pow_le_pow_right₀ (show 1 ≤ n by omega) (show 1 ≤ j+1 by omega)
  have he : Even (n^(j+1)*(n-1)) := by
    rw [pow_succ,mul_assoc]
    exact (Nat.even_mul_pred_self n).mul_left _
  apply sumFactor_nonsquare ha hb hn (hp.trans_le hle) he _ sign
  have hx : (n:ℝ) ≤ (n^(j+1):ℕ) := by exact_mod_cast hle
  linarith only [hx,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (n^(j+1)))]


/-- The same threshold works across every base n ≥ 2. It is the excess
power n^j which pays for the initial size of the gap. -/
theorem excess_power_nonsquare (ha : a ≠ 0) (hb : b ≠ 0)
    (hn : 2 ≤ n) {j : ℕ} (h : 3 ≤ (n:ℝ)^j * (height (b/a) * gap (b/a)^2)) (sign : Bool) :
    ¬ IsSquare (sumFactor a b n (n^(j+1)) sign) := by
  have hp : 0 < n := by omega
  have he : Even (n^(j+1)*(n-1)) := by
    rw [pow_succ,mul_assoc]
    exact (Nat.even_mul_pred_self n).mul_left _
  apply sumFactor_nonsquare ha hb hn (pow_pos hp _) he _ sign
  rw [Nat.cast_pow,pow_succ]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

theorem uniform_exponents (ha : a ≠ 0) (hb : b ≠ 0)
    (hh : 0 < height (b/a)) (hg : 0 < gap (b/a)) :
    ∃ J : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ j : ℕ, J ≤ j → ∀ sign : Bool,
      ¬ IsSquare (sumFactor a b n (n^(j+1)) sign) := by
  let W := height (b/a) * gap (b/a)^2
  have hw : 0 < W := mul_pos hh (pow_pos hg 2)
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (3/W) (by norm_num : (1:ℝ)<2)
  refine ⟨J,?_⟩
  intro n hn j hj sign
  apply excess_power_nonsquare ha hb hn _ sign
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  apply (div_le_iff₀ hw).mp
  exact hJ.le.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans
    (pow_le_pow_left₀ (by norm_num) hn' j))

end FirstPrimes.HeightGap
end
