import GapGeometric

/-! The two signs at the power substitution, with no primality hypothesis. -/
noncomputable section
open NumberField Finset
open scoped Classical
namespace FirstPrimes.HeightGap
variable {K : Type*} [Field K] [NumberField K] {z : K} {n : ℕ}

def signedPower (z : K) (n : ℕ) (b : Bool) := if b then z^n else -(z^n)

omit [NumberField K] in
theorem signed_ne (hz : z ≠ 0) (n : ℕ) (b : Bool) : signedPower z n b ≠ 0 := by
  cases b <;> simp [signedPower,pow_ne_zero n hz]

theorem places_power (hz : z ≠ 0) (hn : 0 < n) (b : Bool) :
    places (signedPower z n b) = places z := by
  have h := signed_ne hz n b
  unfold places
  rw [dif_pos h,dif_pos hz]
  congr 1
  ext w
  simp only [Set.Finite.mem_toFinset,Function.mem_mulSupport]
  rw [signedPower,fsign,map_pow]
  exact not_congr (pow_eq_one_iff_of_nonneg (fpos w z) hn.ne')

theorem log_power (z : K) (n : ℕ) (b : Bool) (v : View K) :
    logAt v (signedPower z n b) = (n:ℝ)*logAt v z := by
  cases v with
  | inl w =>
    have hneg (x : K) : w (-x) = w x := w.1.map_neg _
    have h : w (signedPower z n b) = (w z)^n := by cases b <;> simp [signedPower,hneg]
    simp only [logAt,h,Real.log_pow]
    ring
  | inr w =>
    simp only [logAt,signedPower,fsign,map_pow,Real.log_pow]
    ring

theorem height_power (hz : z ≠ 0) (hn : 0 < n) (b : Bool) :
    height (signedPower z n b) = (n:ℝ) * height z := by
  unfold height
  rw [places_power hz hn,Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  rw [up,up,log_power,mul_max_of_nonneg _ _ (Nat.cast_nonneg n),mul_zero]

theorem gap_power (hz : z ≠ 0) (hn : 0 < n) (b : Bool) :
    gap (signedPower z n b) = gap z := by
  unfold gap
  simp only [height_power hz hn,places_power hz hn]
  congr 1
  funext S
  have hsum : ∑ v ∈ S, down v (signedPower z n b) = (n:ℝ)*∑ v ∈ S, down v z := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro v _
    rw [down,down,log_power,mul_max_of_nonneg _ _ (Nat.cast_nonneg n),mul_zero,mul_neg]
  rw [hsum,mul_div_mul_left _ _ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)]

/-- The geometric sum at either sign of z^n cannot be a square, uniformly in n. -/
theorem power_nonsquare (hz : z ≠ 0) (h : 3 ≤ height z * gap z ^ 2)
    (hn : 2 ≤ n) (b : Bool) :
    ¬ IsSquare (∑ i ∈ range n, (signedPower z n b)^i) := by
  have hp : 0 < n := by omega
  apply geometric_nonsquare (signed_ne hz n b) hn
  rw [height_power hz hp,gap_power hz hp]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

end FirstPrimes.HeightGap
end
