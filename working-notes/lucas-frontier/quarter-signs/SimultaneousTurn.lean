module
import all CommonShift
public import CommonTurn
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CoordinateRestriction
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Curves
public import OAI.NumberTheory.ABC.Transport.HermiteMatrix

/- Adapted from openai/math a2bbc6fd, AlgebraicTransport/HermiteBounds (Apache 2.0). -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open NumberField HorizontalPacket AlgebraicTransport OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Transport.Hermite OAI.LinearAlgebra

variable {s d D m ν q M : ℕ} [NeZero s] [NeZero d]
    {K R : Type} [Field K] [CharZero K] [CommRing R] [Algebra (𝓞 K) R]
    {a σ H δ : ℝ}

abbrev Board (m ν M : ℕ) := Slot m ν × Color 1 m M

def palette (J : JetIndex s 1 d) (f : MvPolynomial (Fin 1) ℤ)
    (j : Board m ν M) : G d ℤ :=
  J.motion (paint f j.2) (point ℤ (fun _ => j.1.1))

def wireBill (m ν : ℕ) (H : ℝ) := 10 * m * ν * (Real.log (2 + m) + H)
def wireLoss (d : ℕ) (σ a : ℝ) := 10 * (d : ℝ)^3 * σ / a

theorem simultaneousTurn (J : JetIndex s 1 d)
    (pos : 0 < σ) (small : σ ≤ a / (2 * (d : ℝ)^3)) (large : (d : ℝ)^3 ≤ σ*q)
    (many : (ν : ℝ) ≤ σ*q)
    (loss : D * (4 * (d : ℝ)^2 * q) ≤ (2 * (d : ℝ)^3 * σ / a) * (m * ν))
    (hD : s ≤ D) (wrap : 1 ≤ δ * (M+1 : ℝ))
    (P : Families d s) (str : P.Strong J.shape a q)
    (t : R) (hH : 0 ≤ H) (x y : 𝓞 K) (hy : y ≠ 0)
    (he : algebraMap (𝓞 K) R y * t = algebraMap (𝓞 K) R x)
    (hxy : ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) :
    ∃ A : Matrix (Board m ν M) (Board m ν M) (𝓞 K),
      ∀ (f : MvPolynomial (Fin 1) ℤ) (z : R), f.totalDegree ≤ D →
        Jet s f (fun _ => t) z →
        Good K P (Unitriangular.map (Int.castRingHom R) ∘ palette J f)
          (fun j => central d z * Unitriangular.map (Int.castRingHom R) (palette J f j))
          A (2 * wireBill m ν H) (2 * wireLoss d σ a + δ) := by
  classical
  obtain ⟨F,hF⟩ := Hermite.commonShift pos small large many loss P str t hH x y hy he hxy
  obtain ⟨B,hB⟩ := Hermite.commonShift pos small large many loss P str (-t) hH (-x) y hy
    (by rw [mul_neg, he, map_neg]) (fun v => by simpa [← v.norm_embedding_eq] using hxy v)
  choose U hu using fun j : Slot m ν => commonTurn (R := R) (K := K) J (fun _ => j.1) P wrap
  let e := Equiv.prodComm (Slot m ν) (Color 1 m M)
  refine ⟨Matrix.blockDiagonal (fun _ => B) *
    ((Matrix.blockDiagonal U).submatrix e e * Matrix.blockDiagonal (fun _ => F)), ?_⟩
  intro f z deg jet
  let u := Unitriangular.map (Int.castRingHom R) ∘ (palette J f : Board m ν M → _)
  let v := fun j : Board m ν M =>
    J.motion (paint f j.2) ((fun _ => t) + point R (fun _ => j.1.1))
  have hu' (j : Board m ν M) : u j = J.motion (paint f j.2) (point R (fun _ => j.1.1)) := by
    simp [u, palette, JetIndex.map_motion, point, Function.comp_def]
    rfl
  have pair (c : Color 1 m M) :
      Good K P (fun j => u (j,c)) (fun j => v (j,c)) F (wireBill m ν H) (wireLoss d σ a) ∧
      Good K P (fun j => v (j,c)) (fun j => u (j,c)) B (wireBill m ν H) (wireLoss d σ a) := by
    have hor := J.horizontal_wire (paint f c) (0 : Fin 1 → R) 0 (NeZero.pos s) hD
      ((degree_paint ..).trans deg)
    have first := hF _ hor
    have last := hB _ (hor.translate t)
    have update (r : R) : Function.update (0 : Fin 1 → R) 0 r = fun _ => r := by
      funext i; fin_cases i; simp
    simp only [eval_taylor_curve, ← add_comm t, add_neg_cancel_left, J.eval_wire, update] at first last
    simp only [hu']
    exact ⟨first,last⟩
  have go : Good K P u v (Matrix.blockDiagonal (fun _ => F)) (wireBill m ν H) (wireLoss d σ a) :=
    Good.blockDiagonal (fun c => (pair c).1)
  have back : Good K P v u (Matrix.blockDiagonal (fun _ => B)) (wireBill m ν H) (wireLoss d σ a) :=
    Good.blockDiagonal (fun c => (pair c).2)
  let v' := fun j : Color 1 m M × Slot m ν => v j.swap
  have turn : Good K P v' (fun j => central d z * v' j) (Matrix.blockDiagonal U) 0 δ :=
    Good.blockDiagonal (fun j => hu j f _ _ jet)
  exact ((go.trans (turn.reindex e e)).trans (back.leftTranslate (central d z))).mono
    (by linarith) (by linarith)

#print axioms simultaneousTurn
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
