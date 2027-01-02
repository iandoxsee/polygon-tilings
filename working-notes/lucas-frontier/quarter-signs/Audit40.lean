import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Parts of the spectral audit. No hypotheses on separation from the unit circle. -/
noncomputable section
namespace Granville.Audit40
open ComplexConjugate Finset

variable {ι : Type*} [Fintype ι]

/-- Reindexing by any permutation which multiplies a summand by the same
nontrivial scalar forces the sum to vanish. -/
theorem twistedSum (r : Equiv.Perm ι) (f : ι → ℂ) {w : ℂ}
    (hne : w ≠ 1) (hr : ∀ i, f (r i) = w * f i) : ∑ i, f i = 0 := by
  have h : (w-1) * ∑ i, f i = 0 := by
    rw [sub_mul, one_mul, Finset.mul_sum, sub_eq_zero]
    simpa only [hr] using Equiv.sum_comp r f
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

/-- Lower left entry of the projector on the row (t,1). -/
def off (t : ℂ) : ℂ := t / ((Complex.normSq t : ℂ) + 1)

/-- A Kummer automorphism fixing the twelfth roots of unity can appear
as either orientation of the rotation in split coordinates. -/
theorem mixedRotation (r : Equiv.Perm ι) (t : ι → ℂ) (sign : ι → Bool)
    {w : ℂ} (hne : w ≠ 1) (hn : Complex.normSq w = 1)
    (hs : ∀ i, sign (r i) = sign i)
    (hr : ∀ i, t (r i) = (if sign i then w else w⁻¹) * t i) :
    ∑ i, off (t i) = 0 := by
  have ha : ∑ i, (if sign i then off (t i) else 0) = 0 := by
    apply twistedSum r _ hne
    intro i
    by_cases h : sign i
    · simp [hs, hr, h, off, Complex.normSq_mul, hn, mul_div_assoc]
    · simp [hs, h]
  have hb : ∑ i, (if sign i then 0 else off (t i)) = 0 := by
    apply twistedSum r _ (show w⁻¹ ≠ 1 from inv_ne_one.mpr hne)
    intro i
    by_cases h : sign i
    · simp [hs, h]
    · simp [hs, hr, h, off, Complex.normSq_mul, hn, mul_div_assoc]
  have hz := congrArg₂ (· + ·) ha hb
  rw [← sum_add_distrib, add_zero] at hz
  refine Eq.trans ?_ hz
  apply sum_congr rfl
  intro i _
  by_cases h : sign i <;> simp [h]

/-- Conjugation paired with a row swap balances both real diagonal sums,
including at fixed points with norm one. -/
theorem diagonals (c : Equiv.Perm ι) (t : ι → ℂ)
    (hn : ∀ i, t i ≠ 0) (hc : ∀ i, t (c i) = (conj (t i))⁻¹) :
    (∑ i, Complex.normSq (t i) / (Complex.normSq (t i) + 1)) =
      (Fintype.card ι : ℝ)/2 ∧
    (∑ i, 1 / (Complex.normSq (t i) + 1)) = (Fintype.card ι : ℝ)/2 := by
  let f (i : ι) := Complex.normSq (t i) / (Complex.normSq (t i) + 1)
  let g (i : ι) := 1 / (Complex.normSq (t i) + 1)
  have hf (i : ι) : f (c i) = g i := by
    dsimp [f,g]
    rw [hc, Complex.normSq_inv, Complex.normSq_conj]
    have h := Complex.normSq_pos.mpr (hn i)
    field_simp
    ring
  have he : ∑ i, g i = ∑ i, f i := by
    simpa only [hf] using Equiv.sum_comp c f
  have h1 (i : ι) : f i + g i = 1 := by
    dsimp [f,g]
    have h := Complex.normSq_pos.mpr (hn i)
    rw [← add_div, div_self (by positivity)]
  have ht : ∑ i, f i + ∑ i, g i = (Fintype.card ι : ℝ) := by
    rw [← sum_add_distrib]
    simp [h1]
  change (∑ i, f i) = _ ∧ (∑ i, g i) = _
  constructor <;> linarith

/-- In EMW (3.6) the factor R multiplies all the constants. The term
4RB/e cancels in the scaling limit. The remaining additive cost at
the chosen interval still fits within the draft's numerical budget. -/
theorem scaledCost {R : ℝ} (h : 0 ≤ R) (hr : R ≤ 4.05) :
    R * (Real.log 8 + Real.log 12 + 4 * (-0.962)) < 3 := by
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  have h12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12:ℝ) = 2^2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (show Real.log 8 + Real.log 12 + 4 * (-0.962) ≤ 0.72 by
      linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]) h) ?_
  linarith

/-- For s = p^(j+1) u at an unramified place, a first-order expansion
with unit (j+1) and integral unit-jet b cannot improve on depth j.
The term e also allows changes of lift of size at most the norm of s. -/
theorem unitJet {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p u b e : K} (j : ℕ) (hp : 0 < ‖p‖) (hp' : ‖p‖ < 1)
    (hj : ‖((j+1:ℕ) : K)‖ = 1) (hu : ‖u‖ = 1)
    (hb : ‖b‖ ≤ 1) (he : ‖e‖ ≤ ‖p‖^(j+1)) :
    ‖((j+1:ℕ) : K) * p^j * u + (p^(j+1)*b + e)‖ = ‖p‖^j := by
  have h1 : ‖((j+1:ℕ) : K) * p^j * u‖ = ‖p‖^j := by
    rw [norm_mul, norm_mul, hj, hu, norm_pow, one_mul, mul_one]
  have h2 : ‖p^(j+1)*b + e‖ < ‖((j+1:ℕ) : K) * p^j * u‖ := by
    rw [h1]
    apply lt_of_le_of_lt (b := ‖p‖^(j+1))
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ he)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) hb
    · rw [pow_succ]
      exact mul_lt_of_lt_one_right (by positivity) hp'
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h2.ne',
    max_eq_left h2.le, h1]

/-- At a genuine local square of multiplicity two and odd residue
characteristic, twice the first-order depth equals the contact depth. -/
theorem squareJet {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p u b e : K} (hp : 0 < ‖p‖) (hp' : ‖p‖ < 1)
    (h2 : ‖(2:K)‖ = 1) (hu : ‖u‖ = 1)
    (hb : ‖b‖ ≤ 1) (he : ‖e‖ ≤ ‖p‖^2) :
    ‖2 * p * u^2 + (p^2*b + e)‖^2 = ‖(p*u)^2‖ := by
  have hv : ‖u^2‖ = 1 := by rw [norm_pow, hu, one_pow]
  have hjet := unitJet 1 hp hp' (by norm_num; exact h2) hv hb he
  norm_num at hjet
  rw [hjet, norm_pow, norm_mul, hu, mul_one]


/-- All failing branches on one level, *across all their parents*, use
roots whose quotients have order dividing 2N. Thus the global loss per
level is at most two labels. The cyclotomic input is explicit. -/
theorem atMostTwo {K : Type*} [Field K] (N d : ℕ) (X : K) (hx : X ≠ 0)
    (hμ : ∀ t : K, t^(N*d) = 1 → t^(N*2) = 1)
    (bad : Finset K) (hbad : ∀ y ∈ bad, y^d = X ∧ ∃ z : K, z^N = y) :
    bad.card ≤ 2 := by
  classical
  by_cases hne : bad.Nonempty
  · obtain ⟨y, hy⟩ := hne
    obtain ⟨hyX,w,rfl⟩ := hbad _ hy
    have hsub : bad ⊆ {w^N, -(w^N)} := by
      intro v hv
      obtain ⟨hvX,z,rfl⟩ := hbad _ hv
      have hquot : (z/w)^(N*d) = 1 := by
        rw [div_pow, pow_mul, pow_mul, hyX, hvX, div_self hx]
      have h2 : (z^N)^2 = (w^N)^2 := by
        have hh := hμ _ hquot
        rw [div_pow, pow_mul, pow_mul] at hh
        have hw : w^N ≠ 0 := fun e => by
          have h0 : (w^N)^2 = 0 := by rw [e]; norm_num
          rw [h0, div_zero] at hh
          exact zero_ne_one hh
        exact (div_eq_one_iff_eq (pow_ne_zero _ hw)).mp hh
      simp only [mem_insert, mem_singleton]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp h2
    exact (card_le_card hsub).trans (by
      simpa only [card_singleton] using card_insert_le (w^N) ({-(w^N)} : Finset K))
  · simp [not_nonempty_iff_eq_empty.mp hne]

/-- Recursive salvage of discarded branches. Good nodes are terminal,
bad nodes split into N children, each of height 1/N times its parent's
height. The accounting starts with one unresolved root. -/
theorem salvage (N : ℕ) (hN : 0 < N) (g b : ℕ → ℕ) (b0 : b 0 = 1)
    (step : ∀ i, g i + b (i+1) = N * b i)
    (hbad : ∀ i, b (i+1) ≤ 2) (j : ℕ) :
    (∑ i ∈ range (j+1), (g i : ℝ) / N^(i+1)) ≥ 1 - 2/(N:ℝ)^(j+1) ∧
    (∑ i ∈ range (j+1), g i) ≤ N + j*(2*N) := by
  have hpos : 0 < (N:ℝ) := by exact_mod_cast hN
  have ht (n : ℕ) : (∑ i ∈ range n, (g i : ℝ) / N^(i+1)) +
      (b n : ℝ) / N^n = 1 := by
    induction n with
    | zero => simp [b0]
    | succ i ih =>
      have hs : (g i : ℝ) + b (i+1) = N*(b i : ℝ) := by exact_mod_cast step i
      rw [sum_range_succ, add_assoc, ← add_div, hs, pow_succ', mul_div_mul_left _ _ hpos.ne']
      exact ih
  constructor
  · have hle : (b (j+1) : ℝ) / (N:ℝ)^(j+1) ≤ 2 / (N:ℝ)^(j+1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hbad j
    linarith [ht (j+1)]
  · induction j with
    | zero =>
      have hs := step 0
      rw [b0,mul_one] at hs
      simpa using (show g 0 ≤ N by omega)
    | succ j ih =>
      rw [sum_range_succ, Nat.succ_mul, ← add_assoc]
      refine Nat.add_le_add ih ?_
      have hle := Nat.mul_le_mul_left N (hbad j)
      rw [Nat.mul_comm N 2] at hle
      have := step (j+1)
      omega

#print axioms mixedRotation
#print axioms diagonals
#print axioms scaledCost
#print axioms unitJet
#print axioms squareJet
#print axioms atMostTwo
#print axioms salvage
end Granville.Audit40
