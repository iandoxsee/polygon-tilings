import PriceReduction
import WideGrid
import OAI.NumberTheory.Transcendence.Arith.Scl
noncomputable section
namespace Granville.FieldData
open Real NumberField LucasContact BoxSplit
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational.Probes

variable {K : Type} [Field K] [NumberField K] {P Q : ℤ} {m k : ℕ}
  (a : FieldData P Q m K) {p : Setup}

set_option maxHeartbeats 1800000 in
theorem fields
    (hr : room p.k (Module.finrank ℚ K) (ht a.g) p.H) :
    (need K p:ℝ) ≤ p.X^20 ∧ (need K p:ℝ) * a.overhead p.s ≤ p.H / (sep p.toParams)^70 := by
  let d : ℝ := Module.finrank ℚ K
  let F := 1 + ht a.g + log p.H
  let b := p.toParams
  have big : 1 ≤ F := by unfold F; linarith [a.hsmall, log_nonneg p.one_le_H]
  have hd : 1 ≤ d := by unfold d; exact_mod_cast Module.finrank_pos
  have hc : sep b ≤ ((2:ℝ)^(b.k^100)) := by
    apply (le_log_iff_exp_le (by positivity : (0:ℝ) < 2^(b.k^100))).mp
    rw [log_pow,Nat.cast_pow]
    have o := Real.log_two_gt_d9
    scl only [b.bounds,o]
  have sp : 1 ≤ sep b := one_le_exp_iff.mpr (by positivity)
  have pk : (b.k:ℝ)^1000 * (2*d)^100 * F < b.H / (sep b)^100 :=
    hr.trans_le (div_le_div_of_nonneg_left b.H_pos.le (by positivity) (pow_le_pow_left₀
      (by positivity) hc 100))
  have top : d^100 ≤ b.H := by
    refine le_trans ?_ (pk.le.trans (div_le_self b.H_pos.le (one_le_pow₀ sp)))
    exact le_trans (pow_le_pow_left₀ (by positivity) (show d ≤ 2*d by linarith) 100)
      ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ b.one_le_k)).trans
        (le_mul_of_one_le_right (by positivity) big))
  have dx : d ≤ b.X^10 := by
    apply le_of_pow_le_pow_left₀ (by decide : 100 ≠ 0) (pow_nonneg b.X_pos.le 10)
    rw [← pow_mul]; exact top.trans_eq b.H_eq
  constructor
  · change ((b.s*(b.s*Module.finrank ℚ K)+b.s+1:ℕ):ℝ) ≤ b.X^20
    push_cast
    change (b.s:ℝ)*(b.s*d)+b.s+1 ≤ _
    scl only [b.bounds,dx]
  have le : log d ≤ log b.H := log_le_log (by positivity)
    ((le_self_pow₀ hd (by decide : 100 ≠ 0)).trans top)
  change ((b.s*(b.s*Module.finrank ℚ K)+b.s+1:ℕ):ℝ) * ((b.s:ℝ)^9 * (2*d)^8 * (1 + ht a.g + log d)) ≤ b.H / (sep b)^70
  push_cast
  have ls : 1+ht a.g+log d ≤ F := add_le_add_right le _
  refine le_trans ?_ (pk.le.trans (div_le_div_of_nonneg_left b.H_pos.le (by positivity)
    (pow_le_pow_right₀ sp (by decide : 70 ≤ 100))))
  change ((b.s:ℝ)*(b.s*d)+b.s+1) * ((b.s:ℝ)^9 * (2*d)^8 * (1 + ht a.g + log d)) ≤ _
  rw [← mul_assoc]
  exact mul_le_mul (by scl only [b.bounds,hd]) ls (by linarith [log_nonneg hd, a.hsmall]) (by positivity)

#print axioms fields
end Granville.FieldData
