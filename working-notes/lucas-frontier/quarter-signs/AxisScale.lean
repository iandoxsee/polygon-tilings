module
public import AxisBounds
import OAI.NumberTheory.Transcendence.Arith.Scl
import Mathlib.RingTheory.Localization.AsSubring

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open NumberField MvPolynomial Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxHeartbeats 1800000 in
private theorem estimate {s d : ℕ} {F : ℝ} (hs : 10^6 ≤ (s:ℝ))
    (hd : 1 ≤ (d:ℝ)) (hf : 1 ≤ F) :
    let N := d * s
    let M := s * (s * d) + s
    let U := 100 * d * F
    let W := (d:ℝ) * (64 * exp (4 * F))
    let L := jetBound N M U W
    let H := (s:ℝ)^9 * (2 * d)^8 * F
    W * (d:ℝ)^2 ≤ exp U ∧ L ≤ exp H ∧ exp U + 1 ≤ exp H ∧
      ∀ J : ℝ, N * (L * exp J) * (L + 1)^M ≤ exp (J + H) := by
  intro N M U W L H
  have a : W * (d:ℝ)^2 ≤ exp U := by scl unfold [W,U] only [hd,hf]
  have fac : (N.factorial:ℝ) ≤ (N:ℝ)^N := by exact_mod_cast Nat.factorial_le_pow N
  let R := (s:ℝ)^6 * (2 * d)^5 * F
  have b : L ≤ exp R := by
    unfold L jetBound
    refine (mul_le_mul_of_nonneg_right fac (by unfold W; positivity)).trans ?_
    let T := (s:ℝ)^3 * (2 * d)^3 * F
    have hy : (exp U + 1)^(M+1) ≤ exp T := by
      scl unfold [U,M,T] only [hd,hs,hf]
    let Z := (s:ℝ)^4 * (2 * d)^4 * F
    have hw : W * (1 + (2 * N) * (exp U + 1)^(M+1)) ≤ exp Z := by
      refine le_trans (b := W * (1 + (2 * N) * exp T)) ?_ ?_
      · have hp : 0 ≤ W := by unfold W; positivity
        gcongr
      · scl unfold [T,Z,W,N] only [hd,hs,hf]
    refine le_trans (b := (N:ℝ)^N * (exp Z)^N) ?_ ?_
    · have hp : 0 ≤ W := by unfold W; positivity
      gcongr
    · scl unfold [R,Z,N] only [hd,hs,hf]
  refine ⟨a,b.trans ?_,?_,fun J => ?_⟩
  · scl unfold [H,R] only [hd,hs,hf]
  · scl unfold [H,U] only [hd,hs,hf]
  · have pl : 0 ≤ L := by unfold L jetBound W; positivity
    rw [exp_add]
    have h : (N:ℝ) * exp R * (exp R + 1)^M ≤ exp H := by
      scl unfold [N,M,H,R] only [hd,hs,hf]
    rw [show N * (L * exp J) * (L + 1)^M = exp J * (N * L * (L+1)^M) by ring]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ h) (exp_pos J).le
    gcongr

/-- A single univariate, additive, bounded jet encoder for the field.
    Its size multiplier and its shift height are uniform in all labels. -/
public theorem scaledJets (K : Type) [Field K] [NumberField K] {s : ℕ} {F : ℝ}
    (hs : 10^6 ≤ (s:ℝ)) (hf : 1 ≤ F) (hr : rootDiscr K ≤ exp (4 * F)) :
    let n := Module.finrank ℚ K
    let H := (s:ℝ)^9 * (2 * n)^8 * F
    ∃ (d : ℤ) (x : 𝓞 K) (f : 𝓞 K →+ MvPolynomial (Fin 1) ℤ), d ≠ 0 ∧
      ‖d‖ ≤ exp H ∧ (∀ v : InfinitePlace K, v (x:K) ≤ exp H) ∧
      (∀ y, (f y).totalDegree ≤ s*(s*n)+s+1) ∧
      (∀ (y : 𝓞 K) (J : ℝ), (∀ v : InfinitePlace K, v (y:K) ≤ exp J) →
        ‖f y‖ ≤ exp (J + H)) ∧
      ∀ (R : Type) [CommRing R] (φ : 𝓞 K →+* R), IsUnit (d:R) →
        ∀ t : R, (d:R) * t = φ x → ∀ y : 𝓞 K, Jet s (f y) (fun _ => t) (φ y) := by
  intro n H
  have sn : 0 < s := by exact_mod_cast (by linarith : 0 < (s:ℝ))
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Module.finrank_pos
  obtain ⟨a,b,c,h⟩ := estimate hs hn hf
  have w : (n:ℝ) * (64 * rootDiscr K) ≤ n * (64 * exp (4 * F)) := by gcongr
  obtain ⟨d,x,f,hd,bd,bx,deg,bf,hj⟩ := boundedJets K sn (by positivity) w a
  exact ⟨d,x,f,hd,bd.trans b,fun v => (bx v).trans c,deg,
    fun y J hy => (bf y _ (exp_pos J).le hy).trans (h J),hj⟩

#print axioms scaledJets
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

