import WideGrid
import OAI.NumberTheory.ABC.Assembly.Setup
import OAI.NumberTheory.Transcendence.Arith.Scl
noncomputable section
namespace OAI.NumberTheory.Lucas
open ABC ABC.Decoder ABC.Effective ABC.Effective.Fold NumberField Real
open ABC.Transport ABC.Transport.BoxAux ABC.Transport.Hermite



variable (p : Params)
open Vojta.Unbounded.LinearForms.Central

set_option maxHeartbeats 900000 in
theorem panelLeak {D : ℕ} (g : Grid p) (re : g.re = exp (-2*(p.s:ℝ)^211))
    (w : Wire p D p.k (copies p)) (ws : w.σ = 1/(p.k:ℝ)) (wd : w.δ = 1/(p.k:ℝ)) :
    pathError p g.r.hub + (2 * g.error + (2 * wireLoss p.s w.σ p.σ.a + w.δ)) +
    pathError p g.r.hub ≤ exp (-p.σ.kappa * p.σ.B) := by
  let E := exp (-p.σ.kappa * p.σ.B)
  have main : pathError p g.r.hub ≤ E/20 := by
    simp only [pathError,E,neg_div,neg_mul]
    scl unfold [Scale.kappa,Scale.B] only [p.bounds,g.r.bounds]
  have aux : 1 / (p.k:ℝ) ≤ E/20 ∧ 2 * wireLoss p.s w.σ p.σ.a ≤ E/20 ∧
      g.re ≤ E/20 ∧ connectorLeak p ≤ E/20 := by
    simp only [re,E,neg_mul,ws]
    scl unfold [wireLoss,Scale.a,connectorLeak,Scale.kappa,Scale.B] only [p.bounds]
  have pad : p.X^100 ≤ g.L := by scl only [p.bounds,g.r.bounds,g.margin]
  have rest : exp (-((g.L / (8 * p.s))/2)) ≤ E/20 ∧
      exp (-((g.r.far / (8 * p.s))/2)) ≤ E/20 := by
    simp only [E,neg_mul]
    scl unfold [Scale.kappa,Scale.B] only [p.bounds,pad,g.r.bounds]
  rw [wd,Grid.error]
  change _ ≤ E
  linarith only [main,aux.1,aux.2.1,aux.2.2.1,aux.2.2.2,rest.1,rest.2,
    show 0 < E from exp_pos _]

#print axioms panelLeak
end OAI.NumberTheory.Lucas
