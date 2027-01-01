module
public import RouteEstimates
public import OAI.NumberTheory.ABC.Transport.HermiteMain
import all VariableRepair
public import OAI.NumberTheory.ABC.Effective.Fold.CongruenceBridge
public import OAI.NumberTheory.ABC.Effective.Fold.BoxExpansion
public import OAI.NumberTheory.ABC.Effective.Fold.BoxScales
public import OAI.NumberTheory.ABC.Effective.Fold.ElementaryMove
public import OAI.NumberTheory.ABC.Transport.BoxMain
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Lines
import OAI.NumberTheory.Transcendence.Arith.Scl

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Lucas
open ABC ABC.Decoder ABC.Effective ABC.Effective.Fold NumberField Real
open ABC.Transport
open ABC.Transport.BoxAux ABC.Transport.Hermite
open Vojta.Unbounded.LinearForms Vojta.Unbounded.LinearForms.HorizontalPacket
open Vojta.Unbounded.LinearForms.Central

variable {p : Params} {P : Families p.s p.s} {D M ν : ℕ} {h : p.Label → ℝ}

/- Quantitative hypotheses for the integer expansion, using the grid and
   shuttles from openai/math a2bbc6fd, ABC/Effective/Fold (Apache 2.0). -/

def plainCost (p : Params) (A B : ℝ) := (p.q:ℝ) * B * exp A
def splitCost (p : Params) (A B : ℝ) : p.Label → ℝ :=
  labelCost (plainCost p A B) (p.q * p.X^610)
def pathError (p : Params) (A : ℝ) := 2 * exp (-A / (64 * p.s))

structure Grid (p : Params) where
  r : Plan p
  L : ℝ
  grid : ∃ j, L = Expansion.level p.s r.hub j
  lo : (p.s:ℝ)^4 ≤ L
  hi : L ≤ p.X^1000
  margin : p.s * r.pad ≤ L / 2
  V : ℝ
  W : ℝ
  σ : ℝ
  rc : ℝ
  re : ℝ
  m : ℕ
  l : ℕ
  hm : 0 < m
  hl : 0 < l
  fits : Fits p.s p.σ.a σ p.q m l
  narrow : (m:ℝ) ≤ p.H^50
  width : (m:ℝ) ≤ exp W
  hV : 0 ≤ V
  vle : V ≤ W
  win : W ≤ -(L / (8 * p.s)) + L
  inv : p.s + wordLength p.s * ((p.s:ℝ) + V) + V ≤ W
  ht (i : p.primes) : wordLength p.s *
    (10 * (m:ℝ) * l * log (2 + m + exp W) + log (1 + (i.val:ℝ) * m * l)) ≤ rc
  he : 0 ≤ re
  leak : let ε := exp (-((L / (8 * p.s))/2))
         wordLength p.s * (10 * (p.s:ℝ)^3 * σ / p.σ.a + 2 * ε + 2 * ε) + 2 * ε ≤ re

namespace Grid
variable (g : Grid p)

def rate (i : p.Label) :=
  (connectorCost p + splitCost p g.r.hub g.r.far + labelCost 0 g.rc : p.Label → ℝ) i
def error := exp (-((g.L / (8 * p.s))/2)) +
    (connectorLeak p + (pathError p g.r.hub + exp (-((g.r.far / (8 * p.s))/2)))) + g.re

/-- All remaining transport comparisons concern only sizes and prices. -/
structure Budget (w : Wire p D M ν) (h : p.Label → ℝ) : Prop where
  size : log (Fintype.card (Board (2*D*M^2) ν M)) + 3 * p.X^1100 + p.X^200 +
    log (Fintype.card (Box p.s g.L × Slot g.m g.l)) ≤ p.H ^ 3
  first (i) : plainCost p g.r.start g.r.hub ≤ p.σ.zeta * h i / (8 * p.σ.n)
  main (i) : plainCost p g.r.hub g.L +
    (2 * g.rate i + 2 * wireBill (2*D*M^2) ν w.H) + plainCost p g.r.hub g.L ≤
    p.σ.zeta * h i / (8 * p.σ.n)
  leak : pathError p g.r.hub + (2 * g.error + (2 * wireLoss p.s w.σ p.σ.a + w.δ)) +
    pathError p g.r.hub ≤ exp (-p.σ.kappa * p.σ.B)

set_option maxHeartbeats 3000000 in
theorem realize (w : Wire p D M ν) (hp : 0 < ν)
    (t : g.Budget w h) (str : P.Strong (singleJetIndex p.s).shape p.σ.a p.q) :
    ∃ b : Boxes p P, b.Lf = g.r.far ∧ b.L = g.r.pad ∧ b.V = g.V ∧ Nonempty (Approach b w h) := by
  classical
  have hs : 1000 ≤ p.s := by scl only [p.s_lo]
  obtain ⟨S⟩ := exists_pad p P.onInt str.onInt (L := g.r.pad)
    (by scl only [p.bounds, g.r.bounds]) (by scl only [p.bounds, g.r.bounds])
  have grow := expand p (S.canMove str.onInt)
  obtain ⟨i,hi⟩ := g.r.grid_hub
  obtain ⟨j,hj⟩ := g.r.grid_far
  obtain ⟨k,hk⟩ := g.grid
  obtain ⟨d₁,l₁,path₁⟩ := grow _ _ _ (by exact (show (p.s:ℝ)^56 ≤ g.r.start by scl only [p.bounds,g.r.bounds]))
    (by scl only [p.bounds,g.r.bounds]) hi (by scl only [p.bounds,g.r.bounds])
  have hhub : (p.s:ℝ)^56 ≤ g.r.hub := by scl only [p.bounds, g.r.bounds]
  have uhub : g.r.hub ≤ (p.s:ℝ)^220 := by scl only [p.bounds, g.r.bounds]
  obtain ⟨d₂,l₂,path₂⟩ := grow _ _ _ hhub uhub hj (by scl only [p.bounds,g.r.bounds])
  obtain ⟨d₃,l₃,path₃⟩ := grow _ _ _ hhub uhub hk g.hi
  let d := d₁*d₂*d₃
  have pd : 0 < d := Nat.mul_pos (Nat.mul_pos path₁.pos path₂.pos) path₃.pos
  have : NeZero d := ⟨pd.ne'⟩
  have : NeZero g.m := ⟨g.hm.ne'⟩
  have : NeZero g.l := ⟨g.hl.ne'⟩
  have hd : d₂ ∣ Fintype.card (Fin d) := by
    rw [Fintype.card_fin]; exact (dvd_mul_left _ d₁).trans (dvd_mul_right _ _)
  obtain ⟨x,hx⟩ := EvenFibers.exists_of_dvd (path₂.left.trans hd)
  obtain ⟨y,hy⟩ := EvenFibers.exists_of_dvd (path₂.right.trans hd)
  have sc := Scales.of_ge hs g.lo
  let b : Boxes p P := {
    L := g.r.pad, Lb := g.L, Lf := g.r.far, V := g.V
    δb := g.L / (8 * p.s), δf := g.r.far / (8 * p.s)
    h := g.rc, e := g.re, err := pathError p g.r.hub
    S := S, hL := by scl only [p.bounds, g.r.bounds]
    I := Fin d, B := Box p.s g.L × Slot g.m g.l
    b := Prod.fst, hb := EvenFibers.fst, scb := sc, margin := g.margin
    x := Box.val ∘ x, g := y, hg := hy
    scf := Scales.of_ge hs (by scl only [p.bounds,g.r.bounds])
    cost := splitCost p g.r.hub g.r.far
    hx := fun i => (p.tiny_box uhub (x i)).mono (le_self_pow₀ p.one_le_X (by decide))
    ride := path₂.ride hd hx hy, he := g.he
    repair := fun l _ _ hz hw eq =>
      (variableRepair str.onInt g.fits (p.prime l) (Nat.cast_le.mp (g.narrow.trans (p.prime_lo l)))
       sc sc.L_nonneg g.win g.width g.hV g.vle g.inv hz hw eq).mono (g.ht l) g.leak }
  have : NeZero ν := ⟨hp.ne'⟩
  have : NeZero (2*D*M^2) := ⟨(Nat.mul_pos
    (Nat.mul_pos (by decide) ((NeZero.pos p.s).trans_le w.hs)) (pow_pos w.hm _)).ne'⟩
  let T := Board (2*D*M^2) ν M
  let B := Box p.s g.L × Slot g.m g.l
  let J := T × (Fin d × S.I) × B
  have hd' : d ∣ Fintype.card J := by
    rw [Fintype.card_prod T _, Fintype.card_prod (Fin d × S.I) B, Fintype.card_prod (Fin d) S.I, Fintype.card_fin]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have h₁ : d₁ ∣ Fintype.card J :=
    ((dvd_mul_right _ d₂).trans (dvd_mul_right _ d₃)).trans hd'
  have h₃ : d₃ ∣ Fintype.card J := (dvd_mul_left _ _).trans hd'
  obtain ⟨minus, hm⟩ := EvenFibers.exists_of_dvd (path₁.left.trans h₁)
  obtain ⟨plus, hplus⟩ := EvenFibers.exists_of_dvd (path₁.right.trans h₁)
  have via := (FoldRide.plain (path₁.ride h₁ hm hplus)).forward
  let box := fun j : J => j.2.2.1
  have hb : EvenFibers box := EvenFibers.fst.comp (EvenFibers.snd.comp EvenFibers.snd)
  have second := FoldRide.plain (path₃.ride h₃ hplus hb)
  refine ⟨b,rfl,rfl,rfl,⟨{
    Minus := Box p.s g.r.start, Plus := Box p.s g.r.hub
    nd := (inferInstance : Nonempty J)
    minus := minus, plus := plus, minus_even := hm, plus_even := hplus
    start := Box.val, hub := Box.val
    initial := plainCost p g.r.start g.r.hub, cost := plainCost p g.r.hub g.L
    err := pathError p g.r.hub
    first := via.mono le_rfl ?_, second := second
    first_le := t.first, cost_le := t.main, err_le := t.leak
    minus_log := ?_, plus_log := ?_, size := ?_ }⟩⟩
  · refine (boxTheorems.log_card hs ?_).trans ?_ <;>
      scl unfold [Scale.B] only [p.bounds, g.r.bounds]
  · refine (boxTheorems.log_card hs ?_).trans ?_ <;>
      scl unfold [Scale.B, Scale.cmask] only [p.bounds, g.r.bounds]
  · change log (Fintype.card (T × (Fin d × S.I) × B)) ≤ _
    have card (A C : Type) [Fintype A] [Fintype C] [Nonempty A] [Nonempty C] :
        log (Fintype.card (A × C)) = log (Fintype.card A) + log (Fintype.card C) := by
      rw [Fintype.card_prod, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    rw [card T, card (Fin d × S.I), card (Fin d), Fintype.card_fin]
    have ld : log d ≤ 3 * p.X^1100 := by
      have a := path₁.pos
      have c := path₂.pos
      have e := path₃.pos
      unfold d
      rw [Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity)]
      linarith only [l₁,l₂,l₃]
    have size : log (Fintype.card T) + 3 * p.X^1100 + p.X^200 + log (Fintype.card B) ≤ p.H^3 := t.size
    linarith only [size,ld,S.log_card]
  · simp only [neg_div, neg_mul]
    scl unfold [Scale.lam, Scale.B] only [p.bounds, g.r.bounds]

#print axioms realize
end Grid
end OAI.NumberTheory.Lucas
