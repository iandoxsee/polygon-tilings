module
public import BuildRoute
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.Algebra.Order.Floor.Semifield
public import AxisBounds

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Lucas
open ABC ABC.Decoder ABC.Effective NumberField Real
open Vojta.Unbounded.LinearForms Vojta.Unbounded.LinearForms.HorizontalPacket
open Vojta.Unbounded.LinearForms.Central
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {K : Type} [Field K] [NumberField K] {p : Params}
    {D M ν : ℕ} {h : p.Label → ℝ} {Axis : Type} [Fintype Axis]

def colCount (K : Type) [Field K] [NumberField K] (s : ℕ) := Module.finrank ℚ K * s
def jetDeg (K : Type) [Field K] [NumberField K] (s : ℕ) := s * (s * Module.finrank ℚ K) + s

theorem tableWithBounds (K : Type) [Field K] [NumberField K] {s : ℕ} (hs : 0 < s)
    {U W H : ℝ} (hw : 0 ≤ W)
    (ht : Module.finrank ℚ K * (64 * rootDiscr K) ≤ W)
    (hu : W * (Module.finrank ℚ K:ℝ)^2 ≤ exp U)
    (hx : exp U + 1 ≤ exp H)
    (hd : jetBound (colCount K s) (jetDeg K s) U W ≤ exp H) :
    let N := colCount K s
    let m := jetDeg K s
    let L := jetBound N m U W
    ∃ u : JetTable K s (m+1) H, ∀ (z : 𝓞 K) (Y : ℝ), 0 ≤ Y →
      (∀ v : InfinitePlace K, v (z:K) ≤ Y) → ‖u.encode z‖ ≤ N * (L * Y) * (L+1)^m := by
  intro N m L
  obtain ⟨d,x,f,nd,bd,bx,deg,norm,jet⟩ := boundedJets K hs hw ht hu
  let y : 𝓞 K := d
  let R := Localization.Away y
  let φ := algebraMap (𝓞 K) R
  let t : R := IsLocalization.Away.invSelf y * φ x
  have eq : φ y * t = φ x := by
    unfold t
    rw [← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
  have dc : φ y = (d:R) := map_intCast φ d
  have unit : IsUnit (d:R) := dc ▸ (IsLocalization.Away.algebraMap_isUnit (S := R) y)
  refine ⟨⟨f,x,y,Int.cast_ne_zero.mpr nd,t,eq,deg,?_,jet R φ unit t (dc ▸ eq)⟩,norm⟩
  intro v
  refine ⟨(bx v).trans hx, ?_⟩
  simpa [y, InfinitePlace.map_intCast, Int.norm_eq_abs] using bd.trans hd

omit [NumberField K] in
theorem shiftBounds (p : Params) (A : Fin p.σ.n → Axis → ℤ)
    (sign : ∀ j x, |A j x| = 1) (z : p.Label → Axis → 𝓞 K)
    (congr : ∀ (l : p.primes) j, (l.val : 𝓞 K)^p.s ∣ z none j - z (some l) j)
    (W : p.Label → ℝ) (house : ∀ i (v : InfinitePlace K) j, v (z i j : K) ≤ exp (W i)) :
    (∀ (l : p.primes) j, (l.val : 𝓞 K)^p.s ∣ shift p A z none j - shift p A z (some l) j) ∧
    ∀ i j (v : InfinitePlace K), v (shift p A z i j : K) ≤ Fintype.card Axis * exp (W i) := by
  constructor
  · intro l j
    rw [shift, shift, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun x _ => ?_)
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (congr l x) _
  intro i j v
  unfold shift
  push_cast
  refine (v.val.sum_le ..).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro x _
  have one : v (A j x : K) = 1 := by
    rw [InfinitePlace.map_intCast, Int.norm_eq_abs, ← Int.cast_abs, sign, Int.cast_one]
  change v ((A j x : K) * (z i x:K)) ≤ _
  rw [map_mul, one, one_mul]
  exact house i v x

#print axioms tableWithBounds
#print axioms shiftBounds
def copies (p : Params) := ⌊1 / (p.k:ℝ) * p.q⌋₊

theorem wireAt (p : Params) (hs : p.s ≤ D) {H : ℝ} (hH : 0 ≤ H) :
    ∃ w : Wire p D p.k (copies p), w.σ = 1 / (p.k:ℝ) ∧ w.δ = 1 / (p.k:ℝ) ∧
      w.H = H ∧ 0 < copies p := by
  have large : (p.s:ℝ)^3 ≤ 1 / (p.k:ℝ) * p.q := by scl only [p.bounds]
  have big : 1 ≤ 1 / (p.k:ℝ) * p.q := (one_le_pow₀ p.one_le_s).trans large
  have lower : (1 / (p.k:ℝ) * p.q) / 2 ≤ copies p := (Nat.div_two_lt_floor big).le
  have pos := p.k_pos
  refine ⟨⟨1 / (p.k:ℝ), 1 / (p.k:ℝ), H, hs, NeZero.pos p.k, hH, by positivity,
    ?_, large, Nat.floor_le (by positivity), ?_, ?_⟩, rfl, rfl, rfl, Nat.floor_pos.mpr big⟩
  · change 1 / (p.k:ℝ) ≤ (1 / (p.s:ℝ)^7) / (2 * (p.s:ℝ)^3)
    scl only [p.bounds]
  · have h1 : 2 ≤ (p.s:ℝ) := by linarith only [p.s_lo]
    have h2 : 0 < p.σ.a := by change 0 < 1 / (p.s:ℝ)^7; positivity
    have h3 : p.σ.a ≤ 1 := one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ p.one_le_s) |>.trans (by norm_num)
    push_cast
    calc
      _ ≤ (D:ℝ) * (2 * p.s * (p.s:ℝ)^2 * p.q) := by gcongr; linarith
      _ = (2 * (p.s:ℝ)^3 * (1 / p.k) / 1) * (2 * D * (p.k:ℝ)^2 *
          (1 / (p.k:ℝ) * p.q / 2)) := by field_simp
      _ ≤ _ := by gcongr
  · rw [one_div, ← div_eq_inv_mul]
    exact (le_div_iff₀ pos).mpr (by linarith)

#print axioms wireAt
end OAI.NumberTheory.Lucas
