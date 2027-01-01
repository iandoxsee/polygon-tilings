module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import all OAI.NumberTheory.ABC.Effective.Rational.Certificates
import OAI.NumberTheory.ABC.Effective.Line.Nonvanishing

/- Variant of OAI.NumberTheory.ABC.Effective.Rational.certificates at
   a2bbc6fd79ca59f967fa6599169d1e688ca75185. The integer lifts can depend on p. -/
namespace OAI.NumberTheory.ABC.Effective.Rational
open ABC ABC.Rational ABC.Witt Filter MvPolynomial

theorem movingCertificates (P : Param)
    {σ ι : Type} [Fintype σ] [DecidableEq σ] [Finite ι]
    (F : Form σ P.E)
    (T : ℕ) (hT : P.s ^ 6 + 2 ≤ T) (haxis : Fintype.card σ ≤ T) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (z : ι → σ → ℤ),
      (∀ i, IsLabel F (z i)) →
      (∀ i ℓ, (eval (z i) (F.a ℓ) : ZMod p) ≠ 0) →
      ∀ target : ι, HasCert
        (fun i j => (z i j : W p P.s (ZMod p)))
        (fun i ℓ => (F.S P.eps T (P.J T) (z i) ℓ).map Int.cast)
        0 target ((P.s : ℝ) ^ 2 * (T * (p : ℝ) ^ (P.s - 1)))
        (P.rho * (T * (p : ℝ) ^ (P.s - 1))) := by
  have hs : 3 ≤ P.s := by
    exact_mod_cast ((by norm_num : (3 : ℝ) ≤ 10 ^ 10).trans P.s_lower)
  let : NeZero P.s := ⟨by omega⟩
  have hn := Line.nonvanishing P.epos P.ele P.sbig (by omega) hT
  filter_upwards [eventually_gt_atTop P.E, hn] with p hp haux
  intro inst z hz hne i
  let v i ℓ := eval (z i) (F.a ℓ)
  obtain ⟨f, hf, hhit⟩ := haux fromDir fromDir_rightInverse
    (v i 0 : W p P.s (ZMod p)) (v i 1)
    (by rw [map_intCast]; exact hne i 1)
    (direction_ne (v i) (hz i).1 (hne i))
  have hres : HasResidual p P.s F P.eps P.rho T z i := by
    refine residual_of_stability Vanishing.stability ?_ F hp (fun j => (hz j).1) hf hhit
    exact P.rho_small.trans (by linarith only [P.epos])
  exact splitLemma hres hs P.rho_pos.le (P.rho_le.trans (by linarith only [P.ele])) haxis

#print axioms movingCertificates
end OAI.NumberTheory.ABC.Effective.Rational

namespace LucasTail

/-- Repair the sum even when every entry is divisible by the clearing factor. -/
theorem repair {R : Type} [CommRing R] [IsDomain R]
    (A B C D M u v : R)
    (err : D*M ∣ A+B-C) (inv : D*M ∣ u*A+v*B-D) :
    ∃ x y z, M ∣ x-1 ∧ M ∣ y-1 ∧ M ∣ z-1 ∧ x*A+y*B=z*C := by
  obtain ⟨t,ht⟩ := err
  obtain ⟨r,hr⟩ := inv
  refine ⟨1+M*(r-t*u),1+M*(r-t*v),1+M*r,⟨r-t*u,by ring⟩,⟨r-t*v,by ring⟩,
    ⟨r,by ring⟩,?_⟩
  linear_combination (1+M*r)*ht - M*t*hr

/-- The averaged deficit and finite-place savings suffice independently of the
    relative archimedean sizes of the three entries. -/
theorem saving {H R M A B : ℝ} (pos : 0 < H) (nonneg : 0 ≤ M) (rad : R ≤ 0.90*H)
    (arch : A ≤ 1.002*H-0.49*(3*(H+1)-M)) (fin : 0.499*M-R/2 ≤ B) :
    A - B < -H/60 := by linarith

#print axioms repair
#print axioms saving
end LucasTail
