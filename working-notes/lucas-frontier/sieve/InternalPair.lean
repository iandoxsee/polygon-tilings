import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-! A single split supplies both comparison rows. The endpoint obstruction
uses a trace pairing and the degree of a polynomial, without a sign hypothesis
on the discriminant. The arithmetic inputs are in internal-pair.md.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.InternalPair

/-- Two sign words have the same local digits. Their sum is the sign of
the product. No cancellation of a possibly singular matrix is needed. -/
theorem internal {A : Type*} [CommRing A] [CharP A 2] {D F H G R E : A}
    (ha : D * (F*G + R) = 0) (hb : D * (H*G + R) = 0)
    (sq : R^2 = E) : D * E * (F+H) = 0 := by
  have hz : D * ((F+H)*G) = 0 := by
    calc
      _ = D * (F*G + R) + D * (H*G + R) - D*(R+R) := by ring
      _ = 0 := by rw [ha,hb,CharTwo.add_self_eq_zero R]; simp
  calc
    _ = D * (F*G + R) * R * (F+H) - D * ((F+H)*G) * R * F := by rw [← sq]; ring
    _ = 0 := by rw [ha,hz]; ring

/-- Once the pair product has constant sign, comparing a totally positive
ratio with the other translates forces the projected digit to be fixed
by each square. The detection premise only needs to hold on the top part. -/
theorem fixed {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
    (h : V →ₗ[ZMod 2] V) (E : V →ₗ[ZMod 2] V)
    (iso : ∀ x y, B (h x) (h y) = B x y)
    (comm : ∀ x, E (h x) = h (E x))
    (test : Set V) (stable : ∀ y ∈ test, ∃ z ∈ test, h z = y)
    (detect : ∀ x, (∀ y ∈ test, B x y = 0) → E x = 0)
    (x : V) (orth : ∀ y ∈ test, B (h x - x) (h y - y) = 0) :
    h (h (E x)) = E x := by
  have e : E (h (h x) - x) = 0 := by
    apply detect
    intro y hy
    obtain ⟨z,hz,rfl⟩ := stable y hy
    have eq := orth z hz
    simp only [map_sub, LinearMap.sub_apply, iso] at eq
    rw [map_sub, LinearMap.sub_apply]
    rw [iso]
    -- use an invariant family of translated tests
    revert eq
    generalize B x z = u, B x (h z) = v, B (h x) z = w
    revert u v w
    decide
  rw [map_sub, comm, comm] at e
  exact sub_eq_zero.mp e

open Polynomial
/-- A rational function with strictly larger numerator degree cannot take
one prescribed value on a set larger than that degree. -/
theorem level {K : Type*} [Field K] {p q : K[X]} (c : K)
    (deg : q.natDegree < p.natDegree) (S : Finset K)
    (eq : ∀ x ∈ S, p.eval x = c * q.eval x) :
    S.card ≤ p.natDegree := by
  have lt : (C c * q).natDegree < p.natDegree :=
    lt_of_le_of_lt (natDegree_C_mul_le c q) deg
  have nz : p - C c * q ≠ 0 := sub_ne_zero.mpr (fun e => lt.ne (congrArg natDegree e.symm))
  have sub : S.val ≤ (p - C c * q).roots := by
    apply Multiset.le_iff_subset S.nodup |>.mpr
    intro x hx
    rw [mem_roots nz, IsRoot.def, eval_sub, eval_mul, eval_C, eq x hx, sub_self]
  exact (Multiset.card_le_card sub).trans ((card_roots' _).trans
    (le_of_eq (natDegree_sub_eq_left_of_natDegree_lt lt)))

#print axioms internal
#print axioms fixed
#print axioms level
end FirstPrimes.InternalPair
