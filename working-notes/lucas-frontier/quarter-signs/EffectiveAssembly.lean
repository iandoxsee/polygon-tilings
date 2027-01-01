module
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Composition
public import LucasPrice.Effective.Price.RepeatedTarget
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Robustness
import all OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.MatchedScales
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.ErrorBounds
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost
public import OAI.NumberTheory.ABC.Effective.Bounds
public import OAI.NumberTheory.ABC.Polar
public import OAI.NumberTheory.ABC.Decoder.Group
import OAI.NumberTheory.Transcendence.Arith.Scl
import all OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Existence

/- Algebraic assembly for one target, adapting ABC.Effective.Assembly and
   Vojta.Unbounded.LinearForms.FiniteObstruction at openai/math
   a2bbc6fd79ca59f967fa6599169d1e688ca75185 (Apache 2.0).
   All heights already include T. The labels allow repeated pullbacks. -/
noncomputable section
namespace OAI.NumberTheory.Lucas
open ABC ABC.Decoder ABC.Witt ABC.Effective NumberField Real Filter
open Vojta.Unbounded.LinearForms Vojta.Unbounded.LinearForms.HorizontalPacket
open Vojta.Unbounded.LinearForms.FiniteObstruction
open OAI.LinearAlgebra
open ABC.Assembly (Fits)

private theorem fits (p : Params) : Fits p.σ p.T p.q := by
  have ht : p.σ.gamma * p.σ.n * p.q = (p.T : ℝ) := by
    simp only [Params.σ, Scale.gamma, Nat.cast_pow]
    exact p.T_eq.symm
  refine ⟨by scl only [p.bounds], ?_, ht.le, ?_⟩
  · exact (Nat.cast_le.mp p.T_lo).trans (Nat.le_self_pow (by decide) _)
  · rw [mul_assoc 2, mul_assoc 2, ht]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)


private theorem packetsAt {d s : ℕ} [NeZero d] [NeZero s] (B : Shape d s) (a : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1/4) {q : ℕ} (hq : d^3 ≤ q) :
    ∃ P : Families d s, P.Strong B a q ∧ ∀ (p : ℕ) [Fact p.Prime], Robust (P p) a q := by
  have h (p : ℕ) [Fact p.Prime] :
      ∃ P : OAI.NumberTheory.ABC.Decoder.Packet (Reduct d s p) p, Supports B P a q ∧ Robust P a q := by
    obtain ⟨o⟩ := NormalForm.nonempty_orbit p B
    obtain ⟨fr, hfr⟩ := frame_realize o q a hq ha ha'
    exact ⟨_, hfr, fr.robust ha.le (ha'.trans (by norm_num))⟩
  exact ⟨fun p _ => (h p).choose, fun p _ => (h p).choose_spec.1, fun p _ => (h p).choose_spec.2⟩


variable {p : Params} {K : Type} [Field K] [NumberField K] {Axis : Type} [Fintype Axis]

@[expose] public def AllCerts (p : Params) (z : p.Label → Axis → 𝓞 K)
    (d : LooseProbeData K p.σ p.Label) : Prop :=
  ∃ᶠ l : ℕ in atTop, ∃ (_ : Fact l.Prime) (red : 𝓞 K →+* W l p.s (ZMod l)),
    ∀ target, HasCert (fun i x => red (z i x))
      (fun i a => (d.probe i a).map (W.base.comp red)) d.first target
      (p.σ.Cstar * p.T * (l : ℝ) ^ (p.s-1)) (p.σ.rho * p.T * (l : ℝ) ^ (p.s-1))

@[expose] public def shift (p : Params) (A : Fin p.σ.n → Axis → ℤ)
    (z : p.Label → Axis → 𝓞 K) (i : p.Label) (j : Fin p.σ.n) : 𝓞 K :=
  ∑ x, (A j x : 𝓞 K) * z i x

public structure Route (p : Params) (h : p.Label → ℝ)
    (y : p.Label → Fin p.σ.n → 𝓞 K) (P : Families p.s p.s) where
  D : Type
  [fin : Fintype D]
  [side : Nonempty D]
  Minus : Type
  Plus : Type
  [finMinus : Fintype Minus]
  [finPlus : Fintype Plus]
  [sideMinus : Nonempty Minus]
  [sidePlus : Nonempty Plus]
  minus : D → Minus
  plus : D → Plus
  minus_even : Transport.EvenFibers minus
  plus_even : Transport.EvenFibers plus
  minus_log : log (Fintype.card Minus) ≤ p.σ.B
  plus_log : log (Fintype.card Plus) ≤ p.σ.cmask * p.σ.B
  start : Minus → G p.s (𝓞 K)
  hub : Plus → G p.s (𝓞 K)
  via : Matrix D D (𝓞 K)
  leg : p.Label → Fin p.σ.n → Matrix D D (𝓞 K)
  size : log (Fintype.card D) ≤ p.H ^ 3
  via_good (i) : AlgebraicTransport.Good K P (start ∘ minus) (hub ∘ plus) via
    (p.σ.zeta * h i / (8 * p.σ.n)) (exp (-p.σ.lam * p.σ.B))
  leg_good (i j) : AlgebraicTransport.Good K P (hub ∘ plus)
    (fun x => hub (plus x) * central p.s (y i j)) (leg i j)
    (p.σ.zeta * h i / (8 * p.σ.n)) (exp (-p.σ.kappa * p.σ.B))
  congr (l : p.primes) (j r c) : (l.val : 𝓞 K) ∣ leg none j r c - leg (some l) j r c

attribute [instance] Route.fin Route.side Route.finMinus Route.finPlus Route.sideMinus Route.sidePlus

section
variable {P : Families p.s p.s} {A : Fin p.σ.n → Axis → ℤ} {z : p.Label → Axis → 𝓞 K}
  (d : LooseProbeData K p.σ p.Label) (net : Route p d.h (shift p A z) P)

open Classical in
private def build : Cost.Data K p.σ p.Label where
  toLooseProbeData := d
  D := net.D
  Minus := net.Minus
  Plus := net.Plus
  minus := net.minus
  plus := net.plus
  even_minus := net.minus_even
  even_plus := net.plus_even
  size_minus := net.minus_log
  size_plus := net.plus_log
  R i j := net.leg i j * net.via
  det_ne i j := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (net.leg_good i j).det_ne (net.via_good i).det_ne
  small i j y x v := by
    refine (((net.leg_good i j).row.mul (net.via_good i).row).entry_le v y x).trans ?_
    rw [exp_le_exp]
    exact le_of_eq (by ring)

private theorem decodable {B : Shape p.s p.s} (mom : Polar.Moments A)
    (strong : P.Strong B p.σ.a p.q)
    (robust : ∀ (l : ℕ) [Fact l.Prime], Robust (P l) p.σ.a p.q)
    (certs : AllCerts p z d) (f : Fin p.σ.N → p.Label) :
    ((build d net).restrict f).Decodable := by
  have hd : (p.s : ℝ) ≤ p.σ.S := le_rfl
  obtain ⟨e, size⟩ := packet_size (σ := p.σ) strong
  have fit := fits p
  have decomp := (net.via_good none).eventually_leaks.and
    (eventually_all.mpr fun i : Fin p.σ.N =>
      eventually_all.mpr fun j => (net.leg_good (f i) j).eventually_leaks)
  refine ⟨e, (certs.and_eventually (size.and ((Polar.polar mom (NeZero.pos p.s) fit.two_le_q).and decomp))).mono ?_⟩
  rintro l ⟨⟨inst, red, cert⟩, sz, hp, hv, hl⟩
  let witness : ((build d net).restrict f).Residue l := {
    red := W.base.comp red
    V := (P l).V
    B := (P l).B
    aspect := packet_aspect hd (strong l)
    «π» := (P l).π
    Fminus := fun m => (P l).F (Unitriangular.map red (net.start m))
    Fplus := fun i j m => (P l).F (Unitriangular.map red (net.hub m * central p.s (shift p A z (f i) j)))
    proj_minus := fun _ => (P l).left_inv _
    proj_plus := fun _ _ _ => (P l).left_inv _
    split := by
      have h := hv red
      have k := fun i j => hl i j red
      have hs := split_of_leaks h k
      simp only [← Matrix.map_mul] at hs
      exact hs
    decode := by
      have sub : ∀ target : Fin p.σ.N, HasCert (fun i x => red (z (f i) x))
          (fun i a => (d.probe (f i) a).map (W.base.comp red)) d.first target
          (p.σ.Cstar * p.T * (l : ℝ) ^ (p.s-1)) (p.σ.rho * p.T * (l : ℝ) ^ (p.s-1)) := by
        intro target
        obtain ⟨g, deg, jet, targetJet⟩ := cert (f target)
        exact ⟨g, deg, fun i => jet (f i), targetJet⟩
      simp_rw [map_mul, map_central, shift, map_sum, map_mul, map_intCast]
      intro target m
      obtain ⟨pol⟩ := @hp inst
      rw [Fintype.card_fin] at pol
      exact robust l pol sub (by positivity) (by
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (degree fit) (by positivity))
        p.σ.beta_pos.le (mul_le_mul_of_nonneg_right (radius hd fit) (by positivity))
        target (fun j => Unitriangular.map red (net.hub (m j))) }
  exact ⟨inst, witness, sz⟩
end

/-- One-target obstruction allowing algebraic labels and congruent algebraic transport. -/
public theorem impossible (d : LooseProbeData K p.σ p.Label)
    (control : Controlled p d) (z : p.Label → Axis → 𝓞 K)
    (bound : Fintype.card Axis ≤ p.Q) (certs : AllCerts p z d)
    (B : Shape p.s p.s)
    (route : ∀ A : Fin p.σ.n → Axis → ℤ, (∀ j x, |A j x| = 1) →
      ∀ P : Families p.s p.s, P.Strong B p.σ.a p.q →
        Nonempty (Route p d.h (shift p A z) P)) : False := by
  have signs : ∃ A : Fin p.σ.n → Axis → ℤ, (∀ j x, |A j x| = 1) ∧ Polar.Moments A := by
    refine Polar.signs p.Q p.two_le_Q ?_ _ _ bound ?_
    · obtain ⟨l, hl⟩ := p.k_pow
      exact ⟨l * 3, by rw [Params.Q, hl, pow_mul]⟩
    · exact dvd_of_eq (pow_mul _ _ _).symm
  obtain ⟨A, sgn, mom⟩ := signs
  have hq : p.s ^ 3 ≤ p.q := by
    exact_mod_cast (show (p.s : ℝ)^3 ≤ p.q by scl only [p.bounds])
  obtain ⟨P, strong, robust⟩ := packetsAt B p.σ.a p.σ.a_pos p.σ.a_le hq
  obtain ⟨net⟩ := route A sgn P strong
  refine Price.obstruction p (build d net) control net.size ?_
    (decodable d net mom strong robust certs)
  intro l j
  change ∀ r c : net.D, (l.val : 𝓞 K) ∣ (net.leg none j * net.via) r c - (net.leg (some l) j * net.via) r c
  intro r c
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (net.congr l j r i) _

#print axioms impossible
end OAI.NumberTheory.Lucas
