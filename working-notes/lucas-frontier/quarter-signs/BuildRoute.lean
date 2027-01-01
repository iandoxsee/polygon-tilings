module
public import FoldedTurn
import all FamilySweep
public import AxisInterpolation

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Lucas
open ABC ABC.Decoder ABC.Effective NumberField Real
open ABC.Transport (EvenFibers)
open Vojta.Unbounded.LinearForms Vojta.Unbounded.LinearForms.HorizontalPacket
open Vojta.Unbounded.LinearForms.Central Vojta.Unbounded.LinearForms.AlgebraicTransport
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {K : Type} [Field K] [NumberField K] {p : Params} {P : Families p.s p.s}
    {D M ν : ℕ} {h : p.Label → ℝ}

/-- Ordinary integer trips. The first one is used unchanged across all channels. -/
structure Approach (b : Boxes p P) (w : Wire p D M ν) (h : p.Label → ℝ) where
  [nd : Nonempty (b.Panel D M ν)]
  Minus : Type
  Plus : Type
  [finMinus : Fintype Minus]
  [finPlus : Fintype Plus]
  [sideMinus : Nonempty Minus]
  [sidePlus : Nonempty Plus]
  minus : b.Panel D M ν → Minus
  plus : b.Panel D M ν → Plus
  minus_even : Transport.EvenFibers minus
  plus_even : Transport.EvenFibers plus
  minus_log : log (Fintype.card Minus) ≤ p.σ.B
  plus_log : log (Fintype.card Plus) ≤ p.σ.cmask * p.σ.B
  start : Minus → G p.s ℤ
  hub : Plus → G p.s ℤ
  size : log (Fintype.card (b.Panel D M ν)) ≤ p.H ^ 3
  initial : ℝ
  cost : ℝ
  err : ℝ
  first : Transport.Trip P.onInt (start ∘ minus) (hub ∘ plus) initial (exp (-p.σ.lam * p.σ.B))
  second : Transport.Ride P.onInt (hub ∘ plus) b.outer cost err
  first_le (i) : initial ≤ p.σ.zeta * h i / (8 * p.σ.n)
  cost_le (i) : cost + b.turnPrice w i + cost ≤ p.σ.zeta * h i / (8 * p.σ.n)
  err_le : err + b.turnLeak w + err ≤ exp (-p.σ.kappa * p.σ.B)

attribute [instance] Approach.finMinus Approach.finPlus Approach.sideMinus Approach.sidePlus

theorem makeRoute (b : Boxes p P) (w : Wire p D M ν) (a : Approach b w h)
    (str : P.Strong (singleJetIndex p.s).shape p.σ.a p.q)
    (u : JetTable K p.s D w.H) (y : p.Label → Fin p.σ.n → 𝓞 K)
    (congr : ∀ (l : p.primes) j, (l.val : 𝓞 K)^p.s ∣ y none j - y (some l) j)
    {Wt Wh : ℝ}
    (normT : ∀ j, ‖u.encode (y none j)‖ ≤ exp Wt)
    (normH : ∀ l j, ‖u.encode (y (some l) j)‖ ≤ exp Wh)
    (wt : 0 ≤ Wt) (wh : 0 ≤ Wh)
    (far : Wt + 7 * (D:ℝ)^2 * M^2 ≤ b.Lf/2)
    (budget : 2 * (p.s : ℝ) + p.s * b.L + p.X ^ 2 + (Wh + 7 * (D:ℝ)^2 * M^2) ≤ b.V) :
    Nonempty (Route p h y P) := by
  classical
  choose W hw cw using fun j => b.sweep w str u (fun i => y i j)
    (fun l => congr l j) (normT j) (fun l => normH l j) wt wh far budget
  obtain ⟨V,hV⟩ := a.first
  obtain ⟨F,hF⟩ := a.second.forward
  obtain ⟨B,hB⟩ := a.second.backward
  let cast := Int.castRingHom (𝓞 K)
  refine ⟨{
    D := b.Panel D M ν, side := a.nd, Minus := a.Minus, Plus := a.Plus
    minus := a.minus, plus := a.plus, minus_even := a.minus_even, plus_even := a.plus_even
    minus_log := a.minus_log, plus_log := a.plus_log, size := a.size
    start := zmap (𝓞 K) ∘ a.start, hub := zmap (𝓞 K) ∘ a.hub
    via := V.map cast
    leg := fun i j => B.map cast * (W j i * F.map cast)
    via_good := fun i => (Good.of_int K (𝓞 K) hV).mono (a.first_le i) le_rfl
    leg_good := ?_, congr := ?_ }⟩
  · intro i j
    have ret := (Good.of_int K (𝓞 K) hB).leftTranslate (central p.s (y i j))
    have eq := hw j i
    simp only [← central_comm p.s (y i j)] at eq ⊢
    exact (((Good.of_int K (𝓞 K) hF).trans eq).trans ret).mono (a.cost_le i) a.err_le
  · intro l j
    exact congrMul (fun r c => by rw [sub_self]; exact dvd_zero _) (congrMul (cw j l)
      (fun r c => by rw [sub_self]; exact dvd_zero _))

#print axioms makeRoute
end OAI.NumberTheory.Lucas
