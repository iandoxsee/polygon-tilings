import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic

/-! An obstruction to squares and (2 + θ) times squares at conductor 25. -/
noncomputable section
namespace FirstPrimes.Index25
open Polynomial AdjoinRoot

abbrev Z4 := ZMod 4
def F {R : Type} [CommRing R] (x : R) : R := x^10 - 10*x^8 + 35*x^6 - x^5 -
  50*x^4 + 5*x^3 + 25*x^2 - 5*x - 1
def f : Z4[X] := F X
abbrev A := AdjoinRoot f
abbrev t : A := AdjoinRoot.root f

theorem degree_f : f.natDegree = 10 := by
  unfold f F
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · compute_degree!
  · refine ne_of_eq_of_ne ?_ (show (1 : Z4) ≠ 0 by decide)
    compute_degree!

theorem monic_f : f.Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 10 degree_f.le
  unfold f F
  compute_degree!

lemma ft : F t = 0 := by
  have h : AdjoinRoot.mk f (F X) = 0 := AdjoinRoot.mk_self
  simpa only [F, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, mk_X] using h

lemma four : (4 : A) = 0 := by
  have h : (4 : Z4) = 0 := by decide
  simpa using congrArg (AdjoinRoot.of f) h

lemma Fdoubling {R : Type} [CommRing R] (x : R) : F (2 - x^2) = F x * F (-x) := by
  unfold F
  ring

lemma root2 : aeval (2 - t^2) f = (0 : A) := by
  have h : F (2 - t^2) = 0 := by rw [Fdoubling, ft, zero_mul]
  change aeval (2 - t^2) (F X) = 0
  simp only [F, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, aeval_X]
  exact h

def σ : A →ₐ[Z4] A := AdjoinRoot.liftHom f (2 - t^2) root2
lemma σt : σ t = 2 - t^2 := AdjoinRoot.liftHom_root f root2

private def Lift (s : A) := ∃ y : A, σ s = s^2 + 2*y

private lemma Lift.add {u v : A} (hu : Lift u) (hv : Lift v) : Lift (u+v) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  refine ⟨a+b-u*v, ?_⟩
  rw [map_add,ha,hb]
  ring

private lemma Lift.mul {u v : A} (hu : Lift u) (hv : Lift v) : Lift (u*v) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  refine ⟨a*v^2+b*u^2+2*a*b, ?_⟩
  rw [map_mul,ha,hb]
  ring

private lemma liftNat (n : ℕ) : Lift (n : A) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ih.add ⟨0, by simp⟩

private lemma liftAll (s : A) : Lift s := by
  induction s using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a =>
      rw [mk_C, ← ZMod.natCast_zmod_val a, map_natCast]
      exact liftNat _
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, mk_X]
      exact ih.mul ⟨1 - t^2, by rw [σt]; ring⟩

theorem square_test (s : A) : σ (s^2) = (s^2)^2 := by
  obtain ⟨y,h⟩ := liftAll s
  rw [map_pow, h]
  linear_combination (y*s^2+y^2) * four


def B (c : Z4) := 1 + AdjoinRoot.of f c * (2 - t)

lemma σB (c : Z4) : σ (B c) = 1 + AdjoinRoot.of f c * t^2 := by
  have fixc : σ (AdjoinRoot.of f c) = AdjoinRoot.of f c := σ.commutes c
  unfold B
  rw [map_add, map_one, map_mul, fixc, map_sub, map_ofNat, σt]
  ring

private def plain (c : Z4) : Z4[X] :=
  C (-2*c)*X^1 + C (c^2-c)*X^2

private def twisted (c : Z4) : Z4[X] :=
  C (-2)*X^2 + C (2*c)*X^3 - C (c^2+c)*X^4

private lemma plain_ne (c : Z4) (h : c ≠ 0) :
    AdjoinRoot.mk f (plain c) ≠ 0 := by
  apply mk_ne_zero_of_natDegree_lt monic_f
  · intro he
    have h1 := congrArg (fun p : Z4[X] => p.coeff 1) he
    have h2 := congrArg (fun p : Z4[X] => p.coeff 2) he
    simp only [plain, coeff_add, coeff_C_mul, coeff_X_pow, coeff_zero] at h1 h2
    norm_num at h1 h2
    exact (show ∀ x : Z4, x ≠ 0 → -2*x = 0 → x^2-x = 0 → False by decide) c h h1 h2
  · rw [degree_f]
    unfold plain
    compute_degree!

private lemma twisted_ne (c : Z4) :
    AdjoinRoot.mk f (twisted c) ≠ 0 := by
  apply mk_ne_zero_of_natDegree_lt monic_f
  · intro he
    have h2 := congrArg (fun p : Z4[X] => p.coeff 2) he
    simp only [twisted, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_zero] at h2
    norm_num at h2
    exact (show (-2 : Z4) ≠ 0 by decide) h2
  · rw [degree_f]
    unfold twisted
    compute_degree!

theorem not_square (c : Z4) (hc : c ≠ 0) (s : A) : B c ≠ s^2 := by
  intro hs
  apply plain_ne c hc
  have he : (B c)^2 - σ (B c) = AdjoinRoot.mk f (plain c) := by
    simp only [σB, plain, map_add, map_mul, map_sub, map_pow, mk_C, mk_X,
      map_neg, map_ofNat]
    unfold B
    change (1 + AdjoinRoot.of f c * (2 - t))^2 - _ = _
    let a := AdjoinRoot.of f c
    linear_combination (a + a^2 - a^2*t) * four
  rw [← he, hs, square_test, sub_self]

theorem not_twisted (c : Z4) (s : A) : B c ≠ (2+t)*s^2 := by
  intro hs
  apply twisted_ne c
  have he : (B c)^2 * σ (2+t) - σ (B c) * (2+t)^2 =
      AdjoinRoot.mk f (twisted c) := by
    simp only [σB, twisted, map_add, map_mul, map_sub, map_pow, mk_C, mk_X,
      map_neg, map_ofNat, σt]
    unfold B
    let a := AdjoinRoot.of f c
    linear_combination (a^2*t^3 - 4*a^2*t + 4*a^2 - a*t^3 - 2*a*t^2 - 2*a*t + 4*a - t) * four
  rw [← he, hs, map_mul, square_test]
  ring


/- Pull the universal obstruction back to the integral power basis. -/
def fZ : ℤ[X] := F X
abbrev O := AdjoinRoot fZ
abbrev θ : O := AdjoinRoot.root fZ
private lemma redRoot : Polynomial.eval₂ (Int.castRingHom A) t fZ = 0 := by
  change Polynomial.eval₂RingHom (Int.castRingHom A) t (F X) = 0
  have hx : Polynomial.eval₂RingHom (Int.castRingHom A) t X = t := by
    change Polynomial.eval₂ (Int.castRingHom A) t X = t
    simp
  simp only [F, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one,
    hx]
  exact ft

def red : O →+* A := AdjoinRoot.lift (Int.castRingHom A) t redRoot

theorem redθ : red θ = t := AdjoinRoot.lift_root redRoot

private lemma redOdd (p : ℤ) (hp : Odd p) : (p : A)^2 = 1 := by
  obtain ⟨k, hk⟩ := hp
  rw [hk]
  push_cast
  linear_combination ((k : A)^2 + k) * four

private lemma notFactors (u : O) (c : Z4) (hc : c ≠ 0) (h : red u = B c) :
    (∀ s : O, u ≠ s^2) ∧ (∀ s : O, u ≠ (2+θ)*s^2) := by
  constructor
  · intro s eq
    apply not_square c hc (red s)
    rw [← h, eq, map_pow]
  · intro s eq
    apply not_twisted c (red s)
    rw [← h, eq, map_mul, map_add, map_ofNat, redθ, map_pow]

/-- The element whose norm is the atom at 25 cannot be a square or λ times one. -/
theorem index25 (p c : ℤ) (hp : Odd p) (hc : ¬ (4 : ℤ) ∣ c) :
    let u := (p : O)^2 + c * (2 - θ)
    (∀ s : O, u ≠ s^2) ∧ (∀ s : O, u ≠ (2+θ)*s^2) := by
  have h : (c : Z4) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hc
  apply notFactors _ _ h
  rw [map_add, map_pow, map_intCast, redOdd p hp, map_mul, map_intCast,
    map_sub, map_ofNat, redθ]
  unfold B
  rw [map_intCast]

/-- Reversing the sign of θ handles the analogous element for index 50. -/
theorem index50 (p c : ℤ) (hp : Odd p) (hc : ¬ (4 : ℤ) ∣ c) :
    let u := (p : O)^2 + c * (2 + θ)
    (∀ s : O, u ≠ s^2) ∧ (∀ s : O, u ≠ (2+θ)*s^2) := by
  have h : -(c : Z4) ≠ 0 := by
    rw [neg_ne_zero, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hc
  apply notFactors _ _ h
  rw [map_add, map_pow, map_intCast, redOdd p hp, map_mul, map_intCast,
    map_add, map_ofNat, redθ]
  unfold B
  rw [map_neg, map_intCast]
  linear_combination (c : A) * four

end FirstPrimes.Index25
