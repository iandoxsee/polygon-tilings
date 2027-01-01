import WideGrid
import OAI.NumberTheory.ABC.Assembly.Setup
import OAI.NumberTheory.Transcendence.Arith.Scl
noncomputable section
namespace OAI.NumberTheory.Lucas
open ABC ABC.Decoder ABC.Effective ABC.Effective.Fold NumberField Real
open ABC.Transport ABC.Transport.BoxAux ABC.Transport.Hermite



variable (p : Params)
open Vojta.Unbounded.LinearForms.Central
set_option maxHeartbeats 3000000 in
theorem panelSize {D : ℕ} (hd : (D:ℝ) ≤ p.X^20)
    (g : Grid p)
    (gm : (g.m:ℝ) ≤ 12*(p.s:ℝ)^2*p.k^2) (gl : (g.l:ℝ) ≤ p.q)
    (w : Wire p D p.k (copies p)) (ws : w.σ = 1/(p.k:ℝ)) :
    log (Fintype.card (Board (2*D*p.k^2) (copies p) p.k)) + 3 * p.X^1100 + p.X^200 +
    log (Fintype.card (Box p.s g.L × Hermite.Slot g.m g.l)) ≤ p.H ^ 3 := by
  have c : sep p ≤ p.X := by scl unfold [sep] only [p.bounds]
  have lb : exp ((p.k:ℝ)^20) ≤ sep p := le_rfl
  have hs : 1000 ≤ p.s := by scl only [p.s_lo]
  have h1 : 1 ≤ D := (NeZero.pos p.s).trans_le w.hs
  have nn : (copies p:ℝ) ≤ p.q := w.many.trans (by rw [ws]; scl only [p.bounds])
  have nc : 0 < copies p := Nat.floor_pos.mpr (by scl only [p.bounds])
  have pp : 0 < 2*D*p.k^2 := Nat.mul_pos (Nat.mul_pos (by decide) h1) (pow_pos (NeZero.pos p.k) _)
  have pl : 0 < p.k := NeZero.pos _
  have rate : 2*(D:ℝ)*p.k^2 ≤ p.X^50 := by scl only [p.bounds,hd]
  have bc := boxTheorems.log_card hs g.lo
  have blog : log (Fintype.card (Box p.s g.L × Hermite.Slot g.m g.l)) ≤ p.X^1050 := by
    have a := g.hm
    have b := g.hl
    have po : 0 < (Fintype.card (Box p.s g.L):ℝ) := by positivity
    rw [Fintype.card_prod, Nat.cast_mul, log_mul po.ne' (by
      simp only [Hermite.Slot,Fintype.card_prod,Fintype.card_fin]; positivity)]
    simp only [Hermite.Slot,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    rw [log_mul (by positivity) (by positivity)]
    have x : log (Fintype.card (Box p.s g.L)) ≤ p.X^1020 := bc.trans
      (by scl only [p.bounds,g.hi])
    have y : log g.m ≤ p.X^50 := (log_le_self (by positivity)).trans (by scl only [p.bounds,gm])
    have z : log g.l ≤ p.X^50 := (log_le_log (by positivity) gl).trans (by scl only [p.bounds])
    exact (add_le_add x (add_le_add y z)).trans (by scl only [p.bounds])
  have board : log (Fintype.card (Board (2*D*p.k^2) (copies p) p.k)) ≤ p.X^100 := by
    simp only [Board,Hermite.Slot,Color,Node,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      pow_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    push_cast
    have z : log (copies p) ≤ p.X^50 := (log_le_log (by positivity) nn).trans
      (by scl only [p.bounds])
    refine (add_le_add (add_le_add (log_le_self (by positivity)) z)
      (mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity))).trans ?_
    scl only [p.bounds,hd]
  refine (add_le_add (add_le_add_left (add_le_add_left board _) _) blog).trans ?_
  scl only [p.bounds]

#print axioms panelSize
end OAI.NumberTheory.Lucas
