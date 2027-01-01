import HeightCriterion
import OAI.NumberTheory.Vojta.Unbounded.RadicalProperties
import Mathlib.Analysis.Complex.ExponentialBounds

/- Explicit parameters, with degree rounding as in openai/math a2bbc6fd,
   ABC.Effective.Rational.ParameterChoice (Apache 2.0). -/
noncomputable section
namespace OAI.NumberTheory.Lucas
open Real NumberField ABC.Effective Vojta.Unbounded

private lemma half_log : 1 / 2 ≤ log 2 := by
  linarith only [one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]

private lemma log_pow2 (n : ℕ) : (n : ℝ) / 2 ≤ log ((2 ^ n : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left half_log (Nat.cast_nonneg n)


private lemma degree {s : ℕ} (k : ℕ) {H : ℝ}
    (hs : 2 ≤ (s : ℝ)) (h : (s : ℝ) ^ 4 ≤ H) :
    ∃ q T : ℕ, H ^ 3 ≤ q ∧ (q : ℝ) ≤ H ^ 4 ∧
      (T : ℝ) = 1 / (s : ℝ) ^ 3 * (k : ℝ) ^ 6 * q := by
  let n := ⌈H ^ 3⌉₊
  have s1 : 1 ≤ (s : ℝ) := by linarith only [hs]
  have H1 : 1 ≤ H := (one_le_pow₀ s1).trans h
  have H3 := one_le_pow₀ (n := 3) H1
  have hn : (n : ℝ) ≤ 2 * H ^ 3 :=
    (Nat.ceil_lt_add_one (zero_le_one.trans H3)).le.trans (by linarith only [H3])
  refine ⟨s ^ 3 * n, k ^ 6 * n, ?_, ?_, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_pow]
    exact (Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ s1))
  · rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (s : ℝ) ^ 3 * (s * H ^ 3) :=
        mul_le_mul_of_nonneg_left
          (hn.trans (mul_le_mul_of_nonneg_right hs (zero_le_one.trans H3)))
          (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, ← pow_succ, pow_succ' H 3]
        exact mul_le_mul_of_nonneg_right h (zero_le_one.trans H3)
  · have : (s : ℝ) ≠ 0 := (zero_lt_one.trans_le s1).ne'
    push_cast
    field_simp


def digits (s : ℕ) := 2 ^ (2 * s ^ 300)
def horizon (b : ℕ) := 2 ^ (2048 * b ^ 10000)

/-- The auxiliary height scale follows from the index cutoff alone,
    given the elementary lower estimate log H ≥ 0.99 log n. -/
theorem heightScale {b n : ℕ} {H : ℝ} (hn : horizon b ≤ n)
    (split : 0.99 * log n ≤ log H) : 1000 * (b : ℝ)^10000 ≤ log H := by
  have hb : (0 : ℝ) < horizon b := by unfold horizon; positivity
  have h := (log_pow2 (2048 * b ^ 10000)).trans (log_le_log hb (Nat.cast_le.mpr hn))
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h
  linarith only [split, h, pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 10000]

theorem parameters {s : ℕ} {ε H : ℝ} (hs : 10^10 ≤ (s : ℝ))
    (pos : 0 < ε) (small : ε ≤ 1/100) (big : 40 ≤ ε * log s)
    (hp : 0 < H) (bound : 1000 * (digits s : ℝ)^10000 ≤ log H) :
    ∃ p : Setup, p.H = H ∧ p.s = s ∧ p.k = digits s ∧ p.eps = ε := by
  let k := digits s
  have hk : exp ((s : ℝ)^300) ≤ k := by
    apply (le_log_iff_exp_le (show (0:ℝ) < k by unfold k digits; positivity)).mp
    refine le_trans ?_ (log_pow2 (2 * s ^ 300))
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    exact le_of_eq (by ring)
  have he (x : ℝ) : x ≤ exp x :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have hs' : 1 ≤ (s : ℝ) := by linarith only [hs]
  have s4 : (s : ℝ) ^ 4 ≤ k :=
    (pow_le_pow_right₀ hs' (by decide : 4 ≤ 300)).trans ((he _).trans hk)
  have k1 : 1 ≤ (k : ℝ) := (one_le_pow₀ hs').trans s4
  let X := exp (log H / 1000)
  have hX : exp ((k : ℝ)^10000) ≤ X :=
    exp_le_exp.mpr ((le_div_iff₀ (by norm_num : (0:ℝ)<1000)).mpr (by rw [mul_comm]; exact bound))
  have hH : H = X ^ 1000 := by
    unfold X
    rw [← exp_nat_mul, Nat.cast_ofNat,
      show (1000 : ℝ) * (log H / 1000) = log H by ring, exp_log hp]
  have kX : (k : ℝ) ≤ X :=
    (le_self_pow₀ k1 (by decide : 10000 ≠ 0)).trans ((he _).trans hX)
  have XH : X ≤ H := hH.symm ▸ le_self_pow₀ (k1.trans kX) (by decide)
  obtain ⟨q, T, qlo, qhi, teq⟩ :=
    degree k (by linarith only [hs]) (s4.trans (kX.trans XH))
  exact ⟨⟨⟨s, k, H, X, q, T, hs, ⟨_, rfl⟩, hk, hX, hH, qlo, qhi, teq⟩,
    ε, pos, small, big⟩, rfl, rfl, rfl, rfl⟩

variable {K : Type} [Field K] [NumberField K]

/-- For the actual projective radical. All unproved construction
    obligations appear in the final argument, build. -/
theorem explicitHeight {s : ℕ} {ε H : ℝ} (hs : 10^10 ≤ (s : ℝ))
    (pos : 0 < ε) (small : ε ≤ 1/100) (big : 40 ≤ ε * log s)
    (hp : 0 < H) (bound : 1000 * (digits s : ℝ)^10000 ≤ log H)
    (a : Fin 3 → K) (ha : a 0 + a 1 = a 2) (nz : ∀ i, a i ≠ 0)
    (balanced : ∀ v : InfinitePlace K, max (v (a 0)) (v (a 1)) = exp H)
    (build : ∀ p : Setup, p.H = H → p.s = s → p.k = digits s → p.eps = ε →
      ∃ c : p.par.Code, Nonempty (Inputs p c a (localRad a))) :
    (0.982 - 18*ε) * H < radical a := by
  obtain ⟨p,h,l,k,e⟩ := parameters hs pos small big hp bound
  obtain ⟨c,⟨w⟩⟩ := build p h l k e
  rw [← e, ← h]
  exact heightCriterion p c a ha (by rw [h]; exact balanced) _
    ⟨localRad_fin nz, (radical_eq_mean a).symm⟩ (localRad_inf a) w

/-- Smaller cutoff on the Lucas branch. The failure radical bound and
    the two constructions are hypotheses, not conclusions of this theorem. -/
theorem noLowRadical {n : ℕ} {H : ℝ}
    (hn : horizon (digits (2^5800)) ≤ n)
    (split : 0.99 * log n ≤ log H) (hp : 0 < H)
    (a : Fin 3 → K) (ha : a 0 + a 1 = a 2) (nz : ∀ i, a i ≠ 0)
    (balanced : ∀ v : InfinitePlace K, max (v (a 0)) (v (a 1)) = exp H)
    (build : ∀ p : Setup, p.H = H → p.s = 2^5800 → p.k = digits (2^5800) → p.eps = 1/100 →
      ∃ c : p.par.Code, Nonempty (Inputs p c a (localRad a))) :
    0.802 * H < radical a := by
  have hs : 10^10 ≤ ((2^5800 : ℕ) : ℝ) := by
    exact_mod_cast (by decide : 10^10 ≤ 2^34).trans
      (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by decide : 34 ≤ 5800))
  have big : 40 ≤ (1/100:ℝ) * log ((2^5800 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
    push_cast
    linarith only [Real.log_two_gt_d9]
  have result := explicitHeight hs (by norm_num) le_rfl big hp (heightScale hn split)
    a ha nz balanced build
  rw [show (0.982:ℝ) - 18*(1/100) = 0.802 by norm_num] at result
  exact result

#print axioms parameters
#print axioms explicitHeight
#print axioms noLowRadical
end OAI.NumberTheory.Lucas
