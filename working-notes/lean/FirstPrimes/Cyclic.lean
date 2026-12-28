import FirstPrimes.Powers
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DedekindDomain.PID

/-! Quotients by primitive linear elements in the integral power basis. -/
namespace FirstPrimes.Cyclic
open FirstPrimes.Index25 FirstPrimes.Powers Ideal
open scoped QuotientGroup
noncomputable section

def B (x d : ℤ) : O := (x:O) - (d:O)*θ

theorem monic : fZ.Monic := by
  unfold fZ F
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one 10
  · compute_degree!
  · compute_degree!

instance freeO : Module.Free ℤ O := monic.free_adjoinRoot
instance finiteO : Module.Finite ℤ O := monic.finite_adjoinRoot

private lemma Hcast {R : Type} [CommRing R] (x d : ℤ) (r : R)
    (h : (x:R) = r*d) : (homogenized x d : R) = (d:R)^10 * F r := by
  unfold homogenized G F
  push_cast
  rw [h]
  ring

theorem theta_root : F θ = 0 := by
  have e : AdjoinRoot.mk fZ (F Polynomial.X) = 0 := AdjoinRoot.mk_self
  simpa only [F, map_add, map_sub, map_pow, map_mul, map_ofNat, map_one,
    AdjoinRoot.mk_X] using e

theorem Hmem (x d : ℤ) (I : Ideal O) (hb : B x d ∈ I) :
    (homogenized x d : O) ∈ I := by
  let q := Ideal.Quotient.mk I
  have h : (x : O ⧸ I) = q θ * d := by
    have e : q (B x d) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
    rw [B, map_sub, map_intCast, map_mul, map_intCast, sub_eq_zero, mul_comm] at e
    exact e
  have he : F (q θ) = 0 := by
    simpa only [F, map_add, map_sub, map_pow, map_mul, map_ofNat, map_one, map_zero]
      using congrArg q theta_root
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_intCast, Hcast x d _ h, he, mul_zero]

theorem Hcop (x d : ℤ) (cop : IsCoprime x d) : IsCoprime (homogenized x d) d := by
  apply IsCoprime.of_add_mul_left_left (z :=
    (5*d*x^3-5*d^3*x)*(x^5+G x d) + d^4*G x d + d^9)
  rw [show homogenized x d + d*((5*d*x^3-5*d^3*x)*(x^5+G x d) + d^4*G x d + d^9)
      = x^10 by unfold homogenized G; ring]
  exact cop.pow_left

private lemma inverse {R : Type} [CommRing R] {u v m d : ℤ}
    (hu : u*m+v*d = 1) (hz : (m:R) = 0) : (v:R)*d = 1 := by
  have h := congrArg (Int.castRingHom R) hu
  simp only [map_one, map_add, map_mul, Int.coe_castRingHom, hz, mul_zero, zero_add] at h
  exact h

theorem cyclic (x d : ℤ) (cop : IsCoprime x d) (I : Ideal O) (hb : B x d ∈ I) :
    Function.Surjective (Int.castRingHom (O ⧸ I)) := by
  let q := Ideal.Quotient.mk I
  have e : q (B x d) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
  rw [B, map_sub, map_intCast, map_mul, map_intCast, sub_eq_zero] at e
  obtain ⟨u,v,hu⟩ := Hcop x d cop
  have hzero : (homogenized x d : O ⧸ I) = 0 := by
    rw [← map_intCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Hmem x d I hb)
  have hinv : (v : O ⧸ I)*d = 1 := inverse hu hzero
  have hr : q θ = ((v*x:ℤ) : O ⧸ I) := by
    rw [Int.cast_mul, e, ← mul_assoc, hinv, one_mul]
  intro z
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  change ∃ a : ℤ, (a : O ⧸ I) = q w
  induction w using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a =>
      refine ⟨a, ?_⟩
      rw [AdjoinRoot.mk_C]
      exact (map_intCast (q.comp (AdjoinRoot.of fZ)) a).symm
    | add p r hp hr =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hr
      exact ⟨a+b, by rw [Int.cast_add, ha, hb, map_add, map_add]⟩
    | monomial n a ih =>
      obtain ⟨b, he⟩ := ih
      exact ⟨b*(v*x), by rw [pow_succ, ← mul_assoc (Polynomial.C a), map_mul, AdjoinRoot.mk_X, map_mul,
          Int.cast_mul, he, hr]⟩

/-- Every quotient containing B and n has at most n elements. -/
theorem upper (x d : ℤ) (cop : IsCoprime x d) (I : Ideal O) (hb : B x d ∈ I)
    (n : ℕ) (hn : 0 < n) (he : (n:O) ∈ I) :
    Finite (O ⧸ I) ∧ Nat.card (O ⧸ I) ≤ n := by
  haveI : NeZero n := ⟨hn.ne'⟩
  let f := Int.castRingHom (O ⧸ I)
  have hf : f n = 0 := by
    change ((n:ℤ) : O ⧸ I) = 0
    rw [Int.cast_natCast, ← map_natCast (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr he
  let g := ZMod.lift n ⟨f.toAddMonoidHom,hf⟩
  have hg : Function.Surjective g := by
    intro t
    obtain ⟨a, ha⟩ := cyclic x d cop I hb t
    exact ⟨a, (ZMod.lift_coe n _ a).trans ha⟩
  exact ⟨Finite.of_surjective g hg,
    (Nat.card_le_card_of_surjective g hg).trans_eq (Nat.card_zmod n)⟩

/-- Evaluation at x/d modulo the homogenized polynomial. -/
theorem evaluation (x d : ℤ) (cop : IsCoprime x d) (m : ℕ)
    (hm : (homogenized x d : ZMod m) = 0) :
    ∃ f : O →+* ZMod m, f (B x d) = 0 := by
  obtain ⟨u,v,hu⟩ := Hcop x d cop
  have h : (v : ZMod m)*d = 1 := inverse hu hm
  let r : ZMod m := v*x
  have hx : (x : ZMod m) = r*d := by
    unfold r
    rw [mul_right_comm, h, one_mul]
  have hf : F r = 0 := by
    rw [Hcast x d r hx] at hm
    have hh := congrArg ((v:ZMod m)^10 * ·) hm
    dsimp only at hh
    rwa [← mul_assoc, ← mul_pow, h, one_pow, one_mul, mul_zero] at hh
  have root : Polynomial.eval₂ (Int.castRingHom (ZMod m)) r fZ = 0 := by
    let q := Polynomial.eval₂RingHom (Int.castRingHom (ZMod m)) r
    have hh : q Polynomial.X = r := by
      change Polynomial.eval₂ (Int.castRingHom (ZMod m)) r Polynomial.X = r
      simp
    change q (F Polynomial.X) = 0
    simp only [F, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, hh]
    exact hf
  refine ⟨AdjoinRoot.lift _ _ root, ?_⟩
  rw [B, map_sub, map_mul, map_intCast, map_intCast, AdjoinRoot.lift_root, hx,
    mul_comm r, sub_self]

theorem lower (I : Ideal O) [Finite (O ⧸ I)] (m : ℕ)
    (f : O →+* ZMod m) (hf : I ≤ RingHom.ker f) : m ≤ Nat.card (O ⧸ I) := by
  let g := Ideal.Quotient.lift I f (fun a ha => hf ha)
  exact (Nat.card_zmod m).symm.trans_le
    (Nat.card_le_card_of_surjective g (ZMod.ringHom_surjective g))

theorem card (x d : ℤ) (cop : IsCoprime x d) (m : ℕ) (pos : 0 < m)
    (val : homogenized x d = (m:ℤ)) :
    Nat.card (O ⧸ Ideal.span {B x d}) = m := by
  let I : Ideal O := Ideal.span {B x d}
  have hb : B x d ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have he := Hmem x d I hb
  rw [val, Int.cast_natCast] at he
  obtain ⟨fin,le⟩ := upper x d cop I hb m pos he
  obtain ⟨f,hf⟩ := evaluation x d cop m (by rw [val, Int.cast_natCast, ZMod.natCast_self])
  exact le.antisymm (lower I m f (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)))

end
end FirstPrimes.Cyclic
