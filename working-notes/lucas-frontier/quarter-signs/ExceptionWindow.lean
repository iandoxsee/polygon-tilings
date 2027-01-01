import EffectiveGranville

noncomputable section
namespace Granville
open Real NumberField LucasContact BoxSplit LayerPrimitive
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded

/-- Above the lower endpoint the coefficient estimate applies. At and
above the upper endpoint even the smallest possible height suffices. -/
def lowerIndex (b : ℕ) := 2 ^ (110 * b ^ 100)
def upperIndex (b : ℕ) := 2 ^ (1443 * b ^ 10000)
def heightCap (b n : ℕ) := exp (1000 * (b:ℝ)^10000 - 0.999999 * log n)

variable {b n : ℕ} {P Q : ℤ}

private theorem digitsLarge : 10^12 ≤ log ((digits (2^5800):ℕ):ℝ) := by
  have hs : 10^12 ≤ ((2^5800 : ℕ) : ℝ) := by
    exact_mod_cast (by decide : 10^12 ≤ 2^40).trans
      (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by decide : 40 ≤ 5800))
  generalize (2^5800:ℕ) = s at *
  have h1 : 1 ≤ (s:ℝ) := by linarith only [hs]
  rw [digits, Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have large := hs.trans (le_self_pow₀ h1 (by decide : 300 ≠ 0))
  linarith only [large, mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (pow_nonneg (Nat.cast_nonneg (α := ℝ) s) 300)]

private theorem windowLogs (hb : 10^12 ≤ log b) (low : lowerIndex b ≤ n) :
    (10:ℝ) ≤ b ∧ 75 * (b:ℝ)^100 ≤ log n ∧
    10^12 ≤ log n ∧ 10^11 ≤ log (log n) := by
  have p := log_le_log (show (0:ℝ) < lowerIndex b by unfold lowerIndex; positivity)
    (Nat.cast_le.mpr low)
  rw [lowerIndex, Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_pow] at p
  have slack : 75 * (b:ℝ)^100 ≤ log n := by
    linarith only [p, mul_le_mul_of_nonneg_left log_two_gt_d9.le
      (pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 100), pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 100]
  have h := hb.trans (log_le_self (Nat.cast_nonneg _))
  have h1 : (1:ℝ) ≤ b := by linarith only [h]
  have bn : (b:ℝ) ≤ log n := by
    linarith only [slack, le_self_pow₀ h1 (by decide : 100 ≠ 0), h1]
  exact ⟨by linarith only [h], slack, h.trans bn, (by norm_num : (10:ℝ)^11 ≤ 10^12).trans
    (hb.trans (log_le_log (zero_lt_one.trans_le h1) bn))⟩

private theorem above (hb : (10:ℝ) ≤ b) (hn : upperIndex b ≤ n) :
    heightCap b n ≤ 1/3 := by
  have p := log_le_log (show (0:ℝ) < upperIndex b by unfold upperIndex; positivity)
    (Nat.cast_le.mpr hn)
  rw [upperIndex, Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_pow] at p
  have h1 : (1:ℝ) ≤ b := by linarith
  have big : 100 ≤ (b:ℝ)^10000 :=
    (show (100:ℝ) ≤ 10^2 by norm_num).trans
      ((pow_le_pow_left₀ (by norm_num) hb 2).trans (pow_le_pow_right₀ h1 (by decide)))
  rw [heightCap, ← le_log_iff_exp_le (by norm_num), log_div (by norm_num) (by norm_num), log_one]
  linarith only [p,big, mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 10000), log_le_self (by norm_num : (0:ℝ) ≤ 3)]

private theorem indices (hb : 10 ≤ (b:ℝ)) : lowerIndex b ≤ upperIndex b := by
  apply pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
  have h1 : 1 ≤ b := Nat.one_le_cast.mp (show (1:ℝ) ≤ b by linarith only [hb])
  exact Nat.mul_le_mul (by decide) (pow_le_pow_right₀ h1 (by decide))

set_option maxHeartbeats 1400000 in
theorem exceptionWindow (hp : Admissible P Q) (eb : b = digits (2^5800))
    (low : lowerIndex b ≤ n) (bad : ¬NewPrime P Q n) :
    n < upperIndex b ∧ |(P:ℝ)| ≤ 2*exp (heightCap b n) ∧
    |(Q:ℝ)| ≤ exp (heightCap b n) ^ 2 := by
  have hb : 10^12 ≤ log b := eb.symm ▸ digitsLarge
  obtain ⟨ten,slack,ln,lln⟩ := windowLogs hb low
  obtain ⟨n3,m,k,L,w,sm,_,old,cost⟩ := peel_at_logs ln lln
  obtain ⟨K,i,j,a,span⟩ := with_span P Q hp m w.posM
  have budget := field_budget_log ten slack w.eq w.posM w.posK sm
    (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))
    (show (Module.finrank ℚ K:ℝ) ≤ 2*m by exact_mod_cast a.degree) a.hsmall
  have kp : (0:ℝ) < k := by exact_mod_cast w.posK
  have mp : (0:ℝ) < m := by exact_mod_cast w.posM
  have ph : 0 < ht a.g := by linarith only [a.hsmall]
  have height : ht a.g < heightCap b n := by
    by_contra! big
    rw [heightCap, ← le_log_iff_exp_le ph] at big
    have eq : log n = log m + log k := by rw [w.eq, Nat.cast_mul, log_mul mp.ne' kp.ne']
    apply bad
    apply effectiveAtHeight targetConstruction a hp n3 w span
    · rw [← eb,log_mul kp.ne' ph.ne']
      linarith only [big,eq,sm]
    · rw [← eb]
      exact budget
    · linarith only [cost, mul_le_mul_of_nonneg_right old ph.le,
        mul_le_mul_of_nonneg_left a.hsmall kp.le, mul_pos kp ph]
  have h := exp_le_exp.mpr height.le
  exact ⟨lt_of_not_ge fun high => height.not_ge ((above ten high).trans a.hsmall),
    (a.coeff hp).1.trans (mul_le_mul_of_nonneg_left h (by norm_num)),
    (a.coeff hp).2.trans (pow_le_pow_left₀ (exp_pos _).le h 2)⟩

theorem sharpTail (P Q : ℤ) (hp : Admissible P Q) (n : ℕ)
    (high : upperIndex (digits (2^5800)) ≤ n) : NewPrime P Q n := by
  have big := digitsLarge.trans (log_le_self (Nat.cast_nonneg _))
  have ten := (show (10:ℝ) ≤ 10^12 by norm_num).trans big
  by_contra bad
  exact (exceptionWindow hp rfl ((indices ten).trans high) bad).1.not_ge high

#print axioms exceptionWindow
#print axioms sharpTail
end Granville
