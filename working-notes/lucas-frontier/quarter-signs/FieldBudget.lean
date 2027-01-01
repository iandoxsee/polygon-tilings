import ExplicitSplit

noncomputable section
namespace Granville
open Real NumberField LucasContact BoxSplit IndexSplit
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded

def room (b : ℕ) (d h H : ℝ) : Prop :=
  (b:ℝ)^1000 * (2*d)^100 * (1+h+log H) < H / ((2:ℝ)^(b^100))^100

set_option maxHeartbeats 1100000 in
theorem field_budget_log {b m k n : ℕ} {d h : ℝ}
    (hb : 10 ≤ (b:ℝ)) (slack : 75 * (b:ℝ)^100 ≤ log n)
    (eq : n = m*k) (mp : 0 < m) (kp : 0 < k)
    (sm : log m ≤ 0.000001 * log n)
    (hd : 0 < d) (deg : d ≤ 2*m) (hh : 1/3 ≤ h) :
    room b d h (k*h) := by
  have bp : (0:ℝ) < b := by linarith
  have bp1 : (1:ℝ) ≤ b := by linarith
  have mp' : (0:ℝ) < m := by exact_mod_cast mp
  have kp' : (0:ℝ) < k := by exact_mod_cast kp
  have hp : 0 < h := by linarith
  have split : log n = log m + log k := by rw [eq, Nat.cast_mul, log_mul mp'.ne' kp'.ne']
  have ln : 0 ≤ log n := by
    rw [split]; exact add_nonneg (log_nonneg (Nat.one_le_cast.mpr mp)) (log_nonneg (Nat.one_le_cast.mpr kp))
  have bp2 : (1000:ℝ) ≤ (b:ℝ)^99 :=
    (show (1000:ℝ) ≤ (b:ℝ)^3 by
      exact (show (1000:ℝ) ≤ 10^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hb 3 :
        (10:ℝ)^3 ≤ (b:ℝ)^3)).trans (pow_le_pow_right₀ bp1 (by decide))
  have kl : log k ≤ log n := by linarith only [split, log_nonneg (Nat.one_le_cast.mpr mp)]
  have f : 1+h+log (k*h) ≤ h * (5 + 3 * log n) := by
    rw [log_mul kp'.ne' hp.ne']
    linarith only [log_le_self hp.le, hh, kl, mul_le_mul_of_nonneg_right hh ln]
  have dl : log (2*d) ≤ 4 + 0.000001 * log n := by
    have q := log_le_log (by positivity : 0 < 2*d)
      (show 2*d ≤ 4*m by linarith only [deg])
    rw [log_mul (by norm_num) mp'.ne'] at q
    linarith only [q, sm, log_le_self (by norm_num : (0:ℝ) ≤ 4)]
  have aux : 0 < 5 + 3 * log n := by linarith
  have fl : log (5 + 3 * log n) ≤ 101 + 0.03 * log n := by
    have c := log_le_self (div_nonneg aux.le (by norm_num : (0:ℝ) ≤ 100))
    rw [log_div aux.ne' (by norm_num)] at c
    linarith only [c, log_le_self (by norm_num : (0:ℝ) ≤ 100)]
  have bl : 1000 * log b ≤ (b:ℝ)^100 := by
    rw [pow_succ]
    exact mul_le_mul bp2 (log_le_self bp.le) (log_nonneg bp1) (by positivity)
  have bh := bp2.trans (pow_le_pow_right₀ bp1 (by decide : 99 ≤ 100))
  unfold room
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left f (by positivity)) ?_
  rw [lt_div_iff₀ (by positivity), ← log_lt_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul hp.ne' aux.ne', log_mul kp'.ne' hp.ne',
    log_pow, log_pow, log_pow, log_pow]
  push_cast
  linarith only [bl, dl, fl, slack, bh, split, sm, mul_le_mul_of_nonneg_left
    log_two_lt_d9.le (pow_nonneg bp.le 100)]

set_option maxHeartbeats 1100000 in
theorem field_budget {b m k n : ℕ} {d h : ℝ}
    (hb : 10 ≤ (b:ℝ)) (hn : horizon b ≤ n)
    (eq : n = m*k) (mp : 0 < m) (kp : 0 < k)
    (sm : log m ≤ 0.000001 * log n)
    (hd : 0 < d) (deg : d ≤ 2*m) (hh : 1/3 ≤ h) :
    room b d h (k*h) := by
  have bp : (0:ℝ) < b := by linarith
  have bp1 : (1:ℝ) ≤ b := by linarith
  have mp' : (0:ℝ) < m := by exact_mod_cast mp
  have kp' : (0:ℝ) < k := by exact_mod_cast kp
  have hp : 0 < h := by linarith
  have split : log n = log m + log k := by rw [eq, Nat.cast_mul, log_mul mp'.ne' kp'.ne']
  have ln : 0 ≤ log n := by
    rw [split]; exact add_nonneg (log_nonneg (Nat.one_le_cast.mpr mp)) (log_nonneg (Nat.one_le_cast.mpr kp))
  have huge := heightScale hn (show 0.99 * log n ≤ log n by linarith only [ln])
  have slack : 75 * (b:ℝ)^100 ≤ log n := by
    exact le_trans (mul_le_mul (by norm_num)
      (pow_le_pow_right₀ bp1 (by decide : 100 ≤ 10000)) (by positivity) (by norm_num)) huge
  exact field_budget_log hb slack eq mp kp sm hd deg hh

#print axioms field_budget_log

/-- Two construction tasks at the height scale, with the field cost supplied.
    No index cutoff or prime-divisor conclusion appears in these inputs. -/
def AtScale : Prop :=
  ∀ (P Q : ℤ), Admissible P Q → ∀ m k : ℕ, 0 < m → 0 < k →
    ∀ (F : Type) [Field F] [NumberField F] (a : FieldData P Q m F),
    ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:F) a.z m)) →
    ∀ p : Setup, p.H = k * ht a.g → p.s = 2^5800 →
      p.k = digits (2^5800) → p.eps = 1/100 →
      room p.k (Module.finrank ℚ F) (ht a.g) p.H →
      ∃ c : p.par.Code, Nonempty (Inputs p c (a.twisted k) (localRad (a.twisted k)))

theorem build_of_atScale (build : AtScale) : BuildLucas := by
  intro P Q hp n hn m k eq mp kp sm F instF nf a span p he hs hb heps
  apply build P Q hp m k mp kp F a span p he hs hb heps
  have ds : 10 ≤ (p.k:ℝ) := (le_trans (by norm_num : (10:ℝ) ≤ 10^10) p.s_lo).trans p.s_le_k
  have nl : horizon p.k ≤ n := by rw [hb]; exact hn
  rw [he]
  exact field_budget ds nl eq mp kp sm (Nat.cast_pos.mpr Module.finrank_pos)
    (show (Module.finrank ℚ F:ℝ) ≤ 2*m by exact_mod_cast a.degree) a.hsmall

theorem uniform_of_atScale (build : AtScale) (P Q : ℤ) (hp : Admissible P Q)
    (n : ℕ) (hn : horizon (digits (2^5800)) ≤ n) : NewPrime P Q n :=
  effectiveTail (build_of_atScale build) P Q hp n hn

#print axioms field_budget
#print axioms uniform_of_atScale
end Granville
