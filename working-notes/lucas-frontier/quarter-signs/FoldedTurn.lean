module
public import FamilySweep
public import PaletteAudit
public import EffectiveAssembly

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Lucas
open ABC ABC.Decoder ABC.Effective ABC.Effective.Fold NumberField Real
open ABC.Transport (Box EvenFibers)
open ABC.Transport.BoxAux
open Vojta.Unbounded.LinearForms Vojta.Unbounded.LinearForms.HorizontalPacket
open Vojta.Unbounded.LinearForms.Central Vojta.Unbounded.LinearForms.AlgebraicTransport
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

/-- The integral expansion data are independent of the number field. -/
structure Boxes (p : Params) (P : Families p.s p.s) where
  L : ℝ
  Lb : ℝ
  Lf : ℝ
  V : ℝ
  δb : ℝ
  δf : ℝ
  h : ℝ
  e : ℝ
  err : ℝ
  S : Pad p P.onInt L
  hL : 0 ≤ L
  I : Type
  B : Type
  [fi : Fintype I]
  [fb : Fintype B]
  [ni : Nonempty I]
  [nb : Nonempty B]
  b : B → Box p.s Lb
  hb : EvenFibers b
  scb : Scales p.s Lb δb
  margin : (p.s : ℝ) * L ≤ Lb/2
  x : I → G p.s ℤ
  g : I → Box p.s Lf
  hg : EvenFibers g
  scf : Scales p.s Lf δf
  cost : p.Label → ℝ
  hx : ∀ i, Tiny (p.X ^ 10) (x i)
  ride : S.routing.ride x (Box.val ∘ g) cost err
  he : 0 ≤ e
  repair (l : p.primes) {z w : G p.s ℤ} : Tiny V z → Tiny V w →
      reduceHom p.s l z = reduceHom p.s l w →
      IdTrip P.onInt l (fun j => (b j).val * z) (fun j => (b j).val * w) h e

attribute [instance] Boxes.fi Boxes.fb Boxes.ni Boxes.nb
variable {p : Params} {P : Families p.s p.s}
    {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra (𝓞 K) R]

namespace Boxes
variable (b : Boxes p P)

abbrev Outer := (b.I × b.S.I) × b.B
def price := connectorCost p + b.cost + labelCost 0 b.h
def leak := exp (-(b.δb/2)) + (connectorLeak p + (b.err + exp (-(b.δf/2)))) + b.e
def front (i : p.Label) (z : b.Outer) :=
  (b.b z.2).val * b.S.enc i (b.g z.1.1).val z.1.2

abbrev Panel (D M ν : ℕ) := Board (2*D*M^2) ν M × b.Outer
def outer {D M ν : ℕ} (j : b.Panel D M ν) := (b.b j.2.2).val

variable {D M ν : ℕ} {Wt Wh : ℝ}

theorem excursions (f : p.Label → MvPolynomial (Fin 1) ℤ)
    (hs : p.s ≤ D) (hm : 1 ≤ M)
    (degree : ∀ i, (f i).totalDegree ≤ D)
    (normT : ‖f none‖ ≤ exp Wt) (normH : ∀ l, ‖f (some l)‖ ≤ exp Wh)
    (wt : 0 ≤ Wt) (wh : 0 ≤ Wh)
    (div : ∀ l : p.primes, ∃ w, f (some l) - f none = (l.val ^ p.s) • w)
    (far : Wt + 7 * (D:ℝ)^2 * M^2 ≤ b.Lf/2)
    (budget : 2 * (p.s : ℝ) + p.s * b.L + p.X ^ 2 + (Wh + 7 * (D:ℝ)^2 * M^2) ≤ b.V) :
    let src := fun (_ : p.Label) (j : b.Panel D M ν) => b.outer j
    let dst := fun (i : p.Label) (j : b.Panel D M ν) =>
      b.front i j.2 * palette (singleJetIndex p.s) (f i) j.1
    FamilyTrip P.onInt Subtype.val src dst b.price b.leak ∧
      FamilyTrip P.onInt Subtype.val dst src b.price b.leak := by
  intro src dst
  have each (j : Board (2*D*M^2) ν M) :=
    nested_palette b.S b.hL b.hb b.scb b.margin b.hg b.scf b.hx b.ride b.he
      b.repair (singleJetIndex p.s) f hs ((NeZero.pos p.s).trans_le hs) hm degree
      normT normH wt wh div far budget j.2 (fun _ => j.1.1)
  constructor <;> apply FamilyTrip.batch <;> intro j
  · simpa only [src, dst, price, leak, Outer, outer, front, palette, mul_assoc] using (each j).1
  · simpa only [src, dst, price, leak, Outer, outer, front, palette, mul_assoc] using (each j).2

#print axioms excursions
end Boxes

/-- Algebraic data independent of both the packet and the signs. -/
structure JetTable (K : Type) [Field K] [NumberField K] (s D : ℕ) (H : ℝ) where
  encode : 𝓞 K →+ MvPolynomial (Fin 1) ℤ
  x : 𝓞 K
  y : 𝓞 K
  hy : y ≠ 0
  t : Localization.Away y
  eq : algebraMap (𝓞 K) (Localization.Away y) y * t = algebraMap (𝓞 K) _ x
  degree (z) : (encode z).totalDegree ≤ D
  size (v : InfinitePlace K) : v x ≤ exp H ∧ v y ≤ exp H
  jet (z) : Jet s (encode z) (fun _ => t) (algebraMap (𝓞 K) _ z)

structure Wire (p : Params) (D M ν : ℕ) where
  σ : ℝ
  δ : ℝ
  H : ℝ
  hs : p.s ≤ D
  hm : 1 ≤ M
  hH : 0 ≤ H
  pos : 0 < σ
  small : σ ≤ p.σ.a / (2 * (p.s : ℝ)^3)
  large : (p.s : ℝ)^3 ≤ σ*p.q
  many : (ν : ℝ) ≤ σ*p.q
  loss : D * (4 * (p.s : ℝ)^2 * p.q) ≤
    (2 * (p.s : ℝ)^3 * σ / p.σ.a) * ((2*D*M^2 : ℕ) * (ν : ℝ))
  wrap : 1 ≤ δ * (M+1 : ℝ)

namespace Boxes
variable {D M ν : ℕ} (b : Boxes p P) (w : Wire p D M ν)
def turnPrice (i : p.Label) := 2 * b.price i + 2 * wireBill (2*D*M^2) ν w.H
def turnLeak := 2 * b.leak + (2 * wireLoss p.s w.σ p.σ.a + w.δ)

theorem sweep (str : P.Strong (singleJetIndex p.s).shape p.σ.a p.q)
    (u : JetTable K p.s D w.H) (y : p.Label → 𝓞 K)
    (congr : ∀ l : p.primes, (l.val : 𝓞 K)^p.s ∣ y none - y (some l))
    {Wt Wh : ℝ}
    (normT : ‖u.encode (y none)‖ ≤ exp Wt)
    (normH : ∀ l, ‖u.encode (y (some l))‖ ≤ exp Wh)
    (wt : 0 ≤ Wt) (wh : 0 ≤ Wh)
    (far : Wt + 7 * (D:ℝ)^2 * M^2 ≤ b.Lf/2)
    (budget : 2 * (p.s : ℝ) + p.s * b.L + p.X ^ 2 + (Wh + 7 * (D:ℝ)^2 * M^2) ≤ b.V) :
    ∃ W : p.Label → Matrix (b.Panel D M ν) (b.Panel D M ν) (𝓞 K),
      (∀ i, Good K P (zmap (𝓞 K) ∘ b.outer)
        (fun j => zmap (𝓞 K) (b.outer j) * central p.s (y i)) (W i)
          (b.turnPrice w i) (b.turnLeak w)) ∧
      ∀ (l : p.primes) i j, (l.val : 𝓞 K) ∣ W none i j - W (some l) i j := by
  obtain ⟨A,hA⟩ := simultaneousTurn (singleJetIndex p.s) w.pos w.small w.large
    w.many w.loss w.hs w.wrap P str u.t w.hH u.x u.y u.hy u.eq u.size
  let f := fun i => u.encode (y i)
  have div (l : p.primes) : ∃ v, f (some l) - f none = (l.val ^ p.s) • v :=
    palette_div_of_additive u.encode _ _ _ (congr l)
  obtain ⟨go,back⟩ := b.excursions (ν := ν) f w.hs w.hm (fun _ => u.degree _)
    normT normH wt wh div far budget
  exact familySweep (b := b.front) (v := fun i => palette (singleJetIndex p.s) (f i))
    (y := y) (A := A) go back (fun i =>
      descendTurn (R := Localization.Away u.y) u.y u.hy (hA (f i) _ (u.degree _) (u.jet _)))

#print axioms sweep
end Boxes
end OAI.NumberTheory.Lucas
