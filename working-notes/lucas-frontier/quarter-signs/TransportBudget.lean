import PanelSize
import PanelLeak
import OAI.NumberTheory.ABC.Assembly.Setup
import OAI.NumberTheory.Transcendence.Arith.Scl
noncomputable section
namespace OAI.NumberTheory.Lucas
open ABC ABC.Decoder ABC.Effective ABC.Effective.Fold NumberField Real
open ABC.Transport ABC.Transport.BoxAux ABC.Transport.Hermite



variable (p : Params)
open Vojta.Unbounded.LinearForms.Central
set_option maxHeartbeats 3000000 in
theorem budgets {D : ℕ} (hd : (D:ℝ) ≤ p.X^20)
    {h : p.Label → ℝ} (ht : h none = p.height none)
    (hu : ∀ l, (p.T:ℝ)*p.H/sep p ≤ h (some l))
    (g : Grid p) (gL : g.L ≤ 2*p.H/(sep p)^3)
    (rc : g.rc = p.q*p.H/(sep p)^30)
    (re : g.re = exp (-2*(p.s:ℝ)^211))
    (gm : (g.m:ℝ) ≤ 12*(p.s:ℝ)^2*p.k^2) (gl : (g.l:ℝ) ≤ p.q)
    (w : Wire p D p.k (copies p)) (ws : w.σ = 1/(p.k:ℝ)) (wd : w.δ = 1/(p.k:ℝ))
    (wh : (D:ℝ)*w.H ≤ p.H/(sep p)^70) : g.Budget w h := by
  have c : sep p ≤ p.X := by scl unfold [sep] only [p.bounds]
  have lb : exp ((p.k:ℝ)^20) ≤ sep p := le_rfl
  have hs : 1000 ≤ p.s := by scl only [p.s_lo]
  have h1 : 1 ≤ D := (NeZero.pos p.s).trans_le w.hs
  have nn : (copies p:ℝ) ≤ p.q := w.many.trans (by rw [ws]; scl only [p.bounds])
  have nc : 0 < copies p := Nat.floor_pos.mpr (by scl only [p.bounds])
  have pp : 0 < 2*D*p.k^2 := Nat.mul_pos (Nat.mul_pos (by decide) h1) (pow_pos (NeZero.pos p.k) _)
  have pl : 0 < p.k := NeZero.pos _
  have rate : 2*(D:ℝ)*p.k^2 ≤ p.X^50 := by scl only [p.bounds,hd]
  have wb : 2 * wireBill (2*D*p.k^2) (copies p) w.H ≤ p.q*p.H/(sep p)^20 := by
    unfold wireBill
    push_cast
    let Y := 2 + 2*(D:ℝ)*p.k^2
    have y : 0 ≤ Y := by unfold Y; positivity
    have z := mul_le_mul_of_nonneg_left (log_le_self y) (Nat.cast_nonneg D)
    calc
      _ = 40 * (p.k:ℝ)^2 * copies p * (D*log Y + D*w.H) := by unfold Y; ring
      _ ≤ 40 * (p.k:ℝ)^2 * copies p * (D*Y + p.H/(sep p)^70) :=
        mul_le_mul_of_nonneg_left (add_le_add z wh) (by positivity)
      _ ≤ _ := by scl unfold [Y] only [p.bounds,c,lb,hd,nn]
  have one : 1 ≤ sep p := one_le_exp_iff.mpr (by positivity)
  have zp : 0 ≤ p.σ.zeta := by unfold Scale.zeta; exact div_nonneg zero_le_one p.s_pos.le
  have np : 0 ≤ 8 * (p.σ.n:ℝ) := by positivity
  let goal := fun (H:ℝ) => p.σ.zeta * H / (8*p.σ.n)
  have mono : Monotone goal := fun _ _ he =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he zp) np
  let low := (p.T:ℝ)*p.H/sep p
  have all (i) : low ≤ h i := by
    cases i with
    | some l => exact hu l
    | none =>
      rw [ht]; exact div_le_self (mul_nonneg (Nat.cast_nonneg _) p.H_pos.le) one
  have initial : plainCost p g.r.start g.r.hub ≤ goal low := by
    scl unfold [plainCost,goal,low,Scale.zeta] only [p.bounds,g.r.bounds,lb,c]
  have small : plainCost p g.r.hub g.L ≤ goal low / 10 ∧
      p.q*p.H/(sep p)^20 ≤ goal low / 10 ∧ p.q*p.H/(sep p)^30 ≤ goal low / 10 ∧
      (p.q:ℝ)*p.X^610 ≤ goal low / 10 ∧ (p.q:ℝ)*p.X^200 ≤ goal low / 10 := by
    scl unfold [plainCost,goal,low,Scale.zeta] only [p.bounds,g.r.bounds,lb,c,gL]
  have target : (p.q:ℝ)*g.r.far*exp g.r.hub ≤ goal (p.T*p.H) / 10 := by
    scl unfold [goal,Scale.zeta] only [p.bounds,g.r.bounds]
  refine ⟨panelSize p hd g gm gl w ws,fun i => initial.trans (mono (all i)),?_,
    panelLeak p g re w ws wd⟩
  intro i
  have cheap := small.1.trans (div_le_div_of_nonneg_right (mono (all i)) (by norm_num))
  have work := wb.trans (small.2.1.trans (div_le_div_of_nonneg_right (mono (all i)) (by norm_num)))
  change _ ≤ goal (h i)
  cases i with
  | none =>
    rw [ht] at cheap work ⊢
    simp only [Grid.rate,Pi.add_apply,connectorCost,splitCost,labelCost_none,Params.height] at cheap work ⊢
    change plainCost p g.r.hub g.r.far ≤ _ at target
    linarith only [cheap,work,target,show 0 ≤ goal (p.T*p.H) from
      div_nonneg (mul_nonneg zp (mul_nonneg (Nat.cast_nonneg _) p.H_pos.le)) np]
  | some l =>
    simp only [Grid.rate,Pi.add_apply,connectorCost,splitCost,labelCost_some,rc]
    have pos : 0 ≤ goal low := div_nonneg (mul_nonneg zp (div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) p.H_pos.le) (zero_le_one.trans one))) np
    linarith only [cheap,work,small.2.2.1,small.2.2.2.1,small.2.2.2.2,mono (hu l),pos]

#print axioms budgets
end OAI.NumberTheory.Lucas
