import IntegralNetwork
import OAI.NumberTheory.ABC.Assembly.Setup
import OAI.NumberTheory.Transcendence.Arith.Scl
noncomputable section
namespace OAI.NumberTheory.Lucas
open ABC ABC.Decoder ABC.Effective ABC.Effective.Fold NumberField Real
open ABC.Transport ABC.Transport.BoxAux ABC.Transport.Hermite

def sep (p : Params) := exp ((p.k:ℝ)^20)

variable (p : Params)
set_option maxHeartbeats 2000000 in
theorem wideGrid :
    ∃ g : Grid p, g.L ≤ 2*p.H/(sep p)^3 ∧
      g.V = p.H/(sep p)^45 ∧ g.rc = p.q*p.H/(sep p)^30 ∧
      g.re = exp (-2*(p.s:ℝ)^211) ∧
      (g.m:ℝ) ≤ 12 * (p.s:ℝ)^2 * p.k^2 ∧ (g.l:ℝ) ≤ p.q := by
  obtain ⟨r⟩ := plan p
  have hh : 0 < r.hub := by scl only [p.bounds,r.bounds]
  have hs : 1000 ≤ p.s := by scl only [p.s_lo]
  have aux : exp ((p.k:ℝ)^20) ≤ p.X := by scl only [p.bounds]
  have c : sep p ≤ p.X := aux
  have lb : exp ((p.k:ℝ)^20) ≤ sep p := le_rfl
  obtain ⟨L, grid, lo, hi⟩ := ABC.Assembly.exists_grid_scale
    (x := p.H/(sep p)^3) p.one_le_s hh (by scl only [p.bounds,r.bounds,c,lb])
  let σ := 1 / (p.k:ℝ)
  obtain ⟨m,l,hm,hl,md,fit⟩ := choose_parameters (s := p.s) (q := p.q) (a := p.σ.a) (σ := σ)
    (by omega) (by scl unfold [Scale.a] only [p.bounds])
    (by scl unfold [Scale.a] only [p.bounds]) (one_div_pos.mpr p.k_pos)
    (by scl unfold [Scale.a,σ] only [p.bounds]) (by scl unfold [σ] only [p.bounds])
  have ml : (m:ℝ) ≤ 12 * (p.s:ℝ)^2 * p.k^2 := by simpa [σ,div_pow] using md
  have ll : (l:ℝ) ≤ p.q := fit.many.trans (mul_le_of_le_one_left (by positivity)
    (one_div_le_one_div_of_le (by norm_num) p.one_le_k |>.trans (by norm_num)))
  have word := boxTheorems.wordLength_le hs
  refine ⟨⟨r,L,grid,?_,?_,?_,p.H/(sep p)^45, p.H/(sep p)^40,σ,
    p.q*p.H/(sep p)^30,exp (-2*(p.s:ℝ)^211),m,l,hm,hl,fit,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    (by rw [← mul_div_assoc] at hi; exact hi),rfl,rfl,rfl,ml,ll⟩
  · scl only [p.bounds,c,lb,lo]
  · scl only [p.bounds,c,lb,hi]
  · scl only [p.bounds,c,lb,lo,r.bounds]
  · scl only [p.bounds,ml]
  · scl only [p.bounds,c,lb,ml]
  · scl only [p.bounds,c,lb]
  · scl only [p.bounds,c,lb]
  · have a : L / (8 * p.s) ≤ L/2 := by scl only [p.bounds,c,lb,lo]
    have b : p.H/(sep p)^40 ≤ L/2 := by scl only [p.bounds,c,lb,lo]
    linarith only [a,b]
  · scl only [p.bounds,c,lb,word]
  · intro i
    let W := p.H/(sep p)^40
    have left : log (2 + m + exp W) ≤ 2 * W := by
      rw [log_le_iff_le_exp (by positivity)]
      have sm : 2 + (m:ℝ) ≤ exp W := by scl unfold [W] only [p.bounds,c,lb,ml]
      have two : 2 ≤ exp W := by linarith only [sm,Nat.cast_nonneg (α := ℝ) m]
      rw [two_mul,exp_add]
      exact (add_le_add_left sm _).trans (by nlinarith only [two])
    have right : log (1 + (i.val:ℝ)*m*l) ≤ W := by
      rw [log_le_iff_le_exp (by positivity)]
      scl unfold [W] only [p.bounds,c,lb,ml,ll,p.prime_hi i]
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left left (by positivity)) right) (Nat.cast_nonneg _))
    scl unfold [W] only [p.bounds,c,lb,word,ml,ll]
  · positivity
  · dsimp only
    scl unfold [σ, Scale.a] only [p.bounds,c,lb,lo,hi,word]

#print axioms wideGrid
end OAI.NumberTheory.Lucas
