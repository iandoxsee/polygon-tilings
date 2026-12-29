import GapPower

/-! A nonsquare test for the homogeneous factors at prime squares
and twice prime squares. The algebra works for every n ≥ 2. -/
noncomputable section
open NumberField Finset
open scoped Classical
namespace FirstPrimes.HeightGap

def homogeneous {R : Type*} [CommRing R] (a b : R) (n : ℕ) (sign : Bool) :=
  ∑ i ∈ range n, (if sign then b^n else -(b^n))^i * (a^n)^(n-1-i)

variable {K : Type*} [Field K] [NumberField K] {a b : K} {n : ℕ}

omit [NumberField K] in
theorem homogeneous_eq (ha : a ≠ 0) (b : K) (n : ℕ) (sign : Bool) :
    homogeneous a b n sign =
      (∑ i ∈ range n, signedPower (b/a) n sign ^ i) * a^(n*(n-1)) := by
  have he : signedPower (b/a) n sign = (if sign then b^n else -(b^n))/a^n := by
    cases sign <;> simp [signedPower,div_pow,neg_div]
  rw [he,pow_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  have hle : i ≤ n-1 := by have := mem_range.mp hi;omega
  rw [div_pow]
  conv_rhs => rhs;rw [← Nat.sub_add_cancel hle,pow_add]
  rw [← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ (pow_ne_zero i (pow_ne_zero n ha))]

theorem homogeneous_nonsquare (ha : a ≠ 0) (hb : b ≠ 0)
    (h : 3 ≤ height (b/a) * gap (b/a) ^ 2) (hn : 2 ≤ n) (sign : Bool) :
    ¬ IsSquare (homogeneous a b n sign) := by
  intro hs
  have hd := hs.div ((Nat.even_mul_pred_self n).isSquare_pow a)
  rw [homogeneous_eq ha, mul_div_cancel_right₀ _ (pow_ne_zero _ ha)] at hd
  exact power_nonsquare (div_ne_zero hb ha) h hn sign hd

theorem homogeneous_integer {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : 3 ≤ height ((b:ℚ)/a) * gap ((b:ℚ)/a) ^ 2) (hn : 2 ≤ n) (sign : Bool) :
    ¬ IsSquare (homogeneous a b n sign) := by
  intro hs
  have hd := hs.map (Int.castRingHom ℚ)
  apply homogeneous_nonsquare (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr hb) h hn sign
  cases sign <;> simpa [homogeneous] using hd

end FirstPrimes.HeightGap
end
