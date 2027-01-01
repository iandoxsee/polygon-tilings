module
import all OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.HermiteBounds
import all OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Existence

/- Adapted from the two imported proofs at openai/math
   a2bbc6fd79ca59f967fa6599169d1e688ca75185.
   Make the quantifier order and finite multiplicity explicit. -/
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Filter

theorem packetsAt {d s : ℕ} [NeZero d] [NeZero s] (B : Shape d s) (a : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1/4) {q : ℕ} (hq : d^3 ≤ q) :
    ∃ P : Families d s, P.Strong B a q ∧ ∀ (p : ℕ) [Fact p.Prime], Robust (P p) a q := by
  have h (p : ℕ) [Fact p.Prime] :
      ∃ P : OAI.NumberTheory.ABC.Decoder.Packet (Reduct d s p) p, Supports B P a q ∧ Robust P a q := by
    obtain ⟨o⟩ := NormalForm.nonempty_orbit p B
    obtain ⟨fr, hfr⟩ := frame_realize o q a hq ha ha'
    exact ⟨_, hfr, fr.robust ha.le (ha'.trans (by norm_num))⟩
  exact ⟨fun p _ => (h p).choose, fun p _ => (h p).choose_spec.1, fun p _ => (h p).choose_spec.2⟩

#print axioms packetsAt
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
open Polynomial OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt Filter NumberField OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Transport.Hermite HorizontalPacket

theorem commonShift {d s D m ν q : ℕ} [NeZero s] {a σ : ℝ} {S : Shape d s}
    (pos : 0 < σ) (small : σ ≤ a / (2 * (d : ℝ)^3)) (large : (d : ℝ)^3 ≤ σ*q)
    (many : (ν : ℝ) ≤ σ*q)
    (loss : D * (4 * (d : ℝ)^2 * q) ≤ (2 * (d : ℝ)^3 * σ / a) * (m * ν))
    (P : Families d s) (str : P.Strong S a q)
    {K R : Type} [Field K] [CharZero K] [CommRing R] [Algebra (𝓞 K) R] {H : ℝ}
    (t : R) (hH : 0 ≤ H) (x y : 𝓞 K) (hy : y ≠ 0)
    (he : algebraMap (𝓞 K) R y * t = algebraMap (𝓞 K) R x)
    (hxy : ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) :
    ∃ M, ∀ g : G d (Polynomial R), Horizontal S g D →
      Good K P (fun j : Slot m ν => Unitriangular.map (evalRingHom (j.1.val : R)) g)
        (fun j => Unitriangular.map (evalRingHom (t + j.1.val)) g) M
        (10 * m * ν * (Real.log (2 + m) + H)) (10 * (d : ℝ)^3 * σ / a) := by
  have fit : Fits d a σ q D m ν := ⟨pos, small, large, many, loss⟩
  refine ⟨cleared x y, fun g curve => Good.mk' (det_cleared_ne x y hy) (row_cleared x y hH hxy) ?_⟩
  filter_upwards [eventually_ge_atTop m] with p hp _ φ k
  have hi : residue K φ y * W.base (φ t) = residue K φ x :=
    (_root_.map_mul (W.base.comp φ) _ _).symm.trans (congrArg _ he)
  rw [map_cleared, cleared_eq hi]
  apply leaks_smul
  simpa only [← eval_map_curve, map_natCast, _root_.map_add, _root_.map_mul, eval_C_matrix]
    using leakage fit _ (str p) hp ((curve.map φ).left k) (φ t)

#print axioms commonShift
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
