import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-! The sign of a Frobenius difference.

Use the local branch f_S(z) at a small place, z^(deg F_S / 2) f_S(1/z)
at a large place. Both share the same multiplication correction as Y_S.
The existence of these branches and the local Frobenius lifts is assumed.
Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.FrobeniusDefect
open Module
noncomputable section

abbrev F := ZMod 2

private theorem bits (a : F) : a = 0 ∨ a = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a

variable {K E W : Type*} [Field K] [CharZero K] [Field E] [CharZero E]
  [AddCommGroup W] [Module F W]

def sgn (K : Type*) [Field K] (a : F) : K := if a = 0 then 1 else -1

theorem sgn_injective : Function.Injective (sgn K) := by
  have h : (1 : K) ≠ -1 := by
    intro e
    have hh : (2 : K) = 0 := one_add_one_eq_two.symm.trans (eq_neg_iff_add_eq_zero.mp e)
    exact two_ne_zero hh
  intro a b
  rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl <;>
    simp [sgn,h,Ne.symm h]

omit [CharZero K] in
theorem sgn_add (a b : F) : sgn K (a+b) = sgn K a * sgn K b := by
  rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl <;>
    simp [sgn, show (1 : F) + 1 = 0 by decide]

omit [CharZero K] [CharZero E] in
theorem map_sgn (e : K →+* E) (a : F) : e (sgn K a) = sgn E a := by
  simp [sgn,apply_ite e]

structure Roots (K W : Type*) [Field K] [AddCommGroup W] where
  y : W → K
  nz : ∀ x, y x ≠ 0
  correction : W → W → K
  compat : ∀ x t, y x * y t = y (x+t) * correction x t

variable {Y : Roots K W}

structure Branch (Y : Roots K W) (E : Type*) [Field E] where
  e : K →+* E
  b : W → E
  sq : ∀ x, e (Y.y x) ^ 2 = b x ^ 2
  compat : ∀ x t, b x * b t = b (x+t) * e (Y.correction x t)

namespace Branch
variable (v : Branch Y E)

omit [CharZero K] [CharZero E] [Module F W] in
theorem nz (x : W) : v.b x ≠ 0 := by
  intro h
  have eq := v.sq x
  rw [h,zero_pow (by decide : 2 ≠ 0)] at eq
  exact pow_ne_zero 2 ((map_ne_zero_iff v.e v.e.injective).mpr (Y.nz x)) eq

def bit (x : W) : F := by
  classical
  exact if v.e (Y.y x) = v.b x then 0 else 1

omit [CharZero K] [CharZero E] [Module F W] in
theorem val (x : W) : v.e (Y.y x) = sgn E (v.bit x) * v.b x := by
  classical
  unfold bit
  split_ifs with h
  · simp [sgn,h]
  · have eq := (sq_eq_sq_iff_eq_or_eq_neg.mp (v.sq x)).resolve_left h
    simp [sgn,eq]

omit [CharZero K] [Module F W] in
theorem bit_add (x t : W) : v.bit (x+t) = v.bit x + v.bit t := by
  apply sgn_injective (K := E)
  apply mul_right_cancel₀ (mul_ne_zero (v.nz x) (v.nz t))
  rw [sgn_add, mul_mul_mul_comm (sgn E (v.bit x)), ← v.val, ← v.val,
    ← map_mul, Y.compat, map_mul, v.val (x+t), v.compat, mul_assoc]

def sign : W →ₗ[F] F where
  toFun := v.bit
  map_add' := v.bit_add
  map_smul' := by
    intro a x
    rcases bits a with rfl | rfl
    · have h := v.bit_add 0 0
      rw [zero_add] at h
      have hz : v.bit 0 = 0 := by
        apply add_left_cancel (a := v.bit 0)
        rw [add_zero]
        exact h.symm
      simp [hz]
    · simp

end Branch

/-- A lift fixing a specified place and carrying each local branch
to the corresponding branch on the translated support. -/
structure Lift (v : Branch Y E) where
  h : W →ₗ[F] W
  σ : K →+* K
  localMap : E →+* E
  commute : ∀ a, localMap (v.e a) = v.e (σ a)
  translate : ∀ x, localMap (v.b x) = v.b (h x)

namespace Lift
variable {v : Branch Y E} (g : Lift v)

def diff : W →ₗ[F] W := LinearMap.id + g.h

def error : W →ₗ[F] F := v.sign.comp g.diff

omit [CharZero K] in
/-- The defect of a global square-root choice is exactly its local sign
on a Frobenius difference. No equivariant choice of roots is required. -/
theorem defect (x : W) :
    Y.y (g.h x) = sgn K (g.error x) * g.σ (Y.y x) := by
  apply v.e.injective
  rw [map_mul, map_sgn, ← g.commute, v.val, v.val,
    map_mul, map_sgn, g.translate, ← mul_assoc, ← sgn_add]
  have eq : g.error x + v.bit x = v.bit (g.h x) := by
    change v.bit (x + g.h x) + v.bit x = _
    rw [v.bit_add, add_right_comm, ← two_smul F, show (2:F) = 0 by decide,
        zero_smul, zero_add]
  rw [eq]

variable {D : Type*} [Field D] [CharZero D] {w : Branch Y D} (k : Lift w)

/-- Two places fixed by the same action give the same sign on its image. -/
theorem same (h : g.h = k.h) (a : g.σ = k.σ) (x : W) :
    v.sign (g.diff x) = w.sign (g.diff x) := by
  have hh : g.diff = k.diff := by rw [diff, diff, h]
  rw [hh]
  change v.sign (k.diff x) = k.error x
  rw [← hh]
  change g.error x = k.error x
  apply sgn_injective (K := K)
  apply mul_right_cancel₀ ((map_ne_zero_iff g.σ g.σ.injective).mpr (Y.nz x))
  rw [← g.defect, h, a, ← k.defect]

/-- Going around a commuting square computes the same total sign.
The two actions may fix different places over different primes. -/
theorem cocycle (h : Function.Commute g.h k.h) (a : Function.Commute g.σ k.σ)
    (x : W) :
    g.error (k.h x) + k.error x = k.error (g.h x) + g.error x := by
  apply sgn_injective (K := K)
  have nz := (map_ne_zero_iff k.σ k.σ.injective).mpr
    ((map_ne_zero_iff g.σ g.σ.injective).mpr (Y.nz x))
  apply mul_right_cancel₀ nz
  have hh : Y.y (g.h (k.h x)) = Y.y (k.h (g.h x)) := congrArg Y.y (h x)
  rw [g.defect, k.defect, k.defect, g.defect, map_mul, map_mul, map_sgn, map_sgn,
      a (Y.y x)] at hh
  rw [sgn_add, sgn_add, mul_assoc, mul_assoc]
  exact hh

/-- On a double difference even signs at different places agree. -/
theorem pair (h : Function.Commute g.h k.h) (a : Function.Commute g.σ k.σ)
    (x : W) :
    v.sign (g.diff (k.diff x)) = w.sign (g.diff (k.diff x)) := by
  have hc : g.diff (k.diff x) = k.diff (g.diff x) := by
    change (x+k.h x)+g.h (x+k.h x) = (x+g.h x)+k.h (x+g.h x)
    rw [map_add, map_add, h x, add_add_add_comm]
  have e : g.error (k.diff x) = k.error (g.diff x) := by
    change g.error (x+k.h x) = k.error (x+g.h x)
    rw [map_add, map_add]
    have hh := g.cocycle k h a x
    have c : ∀ b : F, b + b = 0 := by decide
    calc
      _ = g.error x + (g.error (k.h x) + k.error x) + k.error x := by
        rw [add_assoc, add_assoc, c, add_zero]
      _ = _ := by
        rw [hh, add_comm (k.error (g.h x)), ← add_assoc, c, zero_add, add_comm]
  change v.sign (g.diff (k.diff x)) = w.sign (k.diff (g.diff x)) at e
  rw [← hc] at e
  exact e

end Lift

variable {I J : Type*}
    {L : J → Type*} [∀ v, Field (L v)] [∀ v, CharZero (L v)]
    (v : ∀ j : J, Branch Y (L j)) (g : ∀ j, Lift (v j))
    (p : J → I) (V : Submodule F W)

/-- p assigns a local place its rational prime. Places over the same
prime use the same action. On a product of the differences every
nonempty set of places costs at most one dimension, regardless of the
number of rational primes or the orders of their Frobenii. -/
theorem simultaneous [FiniteDimensional F W]
    (base : J)
    (sameH : ∀ i j, p i = p j → (g i).h = (g j).h)
    (sameA : ∀ i j, p i = p j → (g i).σ = (g j).σ)
    (commH : ∀ i j, Function.Commute (g i).h (g j).h)
    (commA : ∀ i j, Function.Commute (g i).σ (g j).σ)
    (one : ∀ i, ∀ x ∈ V, ∃ y, (g i).diff y = x)
    (two : ∀ i j, p i ≠ p j → ∀ x ∈ V, ∃ y, (g i).diff ((g j).diff y) = x) :
    ∃ l : V →ₗ[F] F, (∀ i (x : V), (v i).sign x = l x) ∧
      finrank F V ≤ finrank F (LinearMap.ker l) + 1 := by
  let l := (v base).sign.comp V.subtype
  refine ⟨l,?_,?_⟩
  · intro i x
    change (v i).sign x.val = (v base).sign x.val
    by_cases h : p i = p base
    · obtain ⟨y,hy⟩ := one i x.val x.property
      rw [← hy]
      exact (g i).same (g base) (sameH _ _ h) (sameA _ _ h) y
    · obtain ⟨y,hy⟩ := two i base h x.val x.property
      rw [← hy]
      exact (g i).pair (g base) (commH _ _) (commA _ _) y
  · have h : finrank F (LinearMap.range l) ≤ 1 :=
      (LinearMap.range l).finrank_le.trans_eq (finrank_self F)
    have e := l.finrank_range_add_finrank_ker
    omega

omit [CharZero K] in
/-- Choosing a common sign at every finite place costs no dimension
if we orient the roots on V. The new choices retain compatibility. -/
theorem orient (l : V →ₗ[F] F) (common : ∀ i (x : V), (v i).sign x = l x) :
    ∃ y : V → K, (∀ i x, (v i).e (y x) = (v i).b x) ∧
      (∀ x, y x ^ 2 = Y.y x ^ 2) ∧
      (∀ x t, y x * y t = y (x+t) * Y.correction x t) := by
  refine ⟨fun x => sgn K (l x) * Y.y x,?_,?_,?_⟩
  · intro i x
    have e : (v i).bit x = l x := common i x
    rw [map_mul, map_sgn, (v i).val, e, ← mul_assoc, ← sgn_add,
      ← two_smul F, show (2:F) = 0 by decide, zero_smul]
    simp [sgn]
  · intro x
    rcases bits (l x) with h|h <;> simp [sgn,h]
  · intro x t
    simp only [mul_mul_mul_comm (sgn K (l x)) (Y.y x) (sgn K (l t)) (Y.y t),
      Y.compat, map_add, sgn_add, Submodule.coe_add, mul_assoc]

section Factors

variable (d : I → W →ₗ[F] W)
    (h : ∀ i j, Function.Commute (d i) (d j))

def run (l : List I) (x : W) : W := l.foldr (fun i y => d i y) x

include h
theorem factor {i : I} {l : List I} (hi : i ∈ l) (x : W) :
    ∃ y, d i y = run d l x := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    change ∃ y, d i y = d j (run d l x)
    rcases List.mem_cons.mp hi with rfl|h'
    · exact ⟨_,rfl⟩
    · obtain ⟨y,hy⟩ := ih h'
      exact ⟨d j y,(h i j y).trans (congrArg (d j) hy)⟩

theorem factors {i j : I} {l : List I} (hi : i ∈ l) (hj : j ∈ l)
    (hne : i ≠ j) (x : W) : ∃ y, d i (d j y) = run d l x := by
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    change ∃ y, d i (d j y) = d k (run d l x)
    rcases List.mem_cons.mp hi with rfl|h₁
    · obtain ⟨y,hy⟩ := factor d h ((List.mem_cons.mp hj).resolve_left (Ne.symm hne)) x
      exact ⟨y,congrArg _ hy⟩
    rcases List.mem_cons.mp hj with rfl|h₂
    · obtain ⟨y,hy⟩ := factor d h h₁ x
      exact ⟨y,(h _ _ y).trans (congrArg _ hy)⟩
    obtain ⟨y,hy⟩ := ih h₁ h₂
    refine ⟨d k y,?_⟩
    rw [h j k y, h i k (d j y), hy]

/-- V can be any subspace in the image of the full product of the
Frobenius differences. One index i per place j is allowed to repeat. -/
theorem aligned [FiniteDimensional F W] (base : J)
    (atPlace : ∀ i, d (p i) = (g i).diff)
    (sameH : ∀ i j, p i = p j → (g i).h = (g j).h)
    (sameA : ∀ i j, p i = p j → (g i).σ = (g j).σ)
    (commH : ∀ i j, Function.Commute (g i).h (g j).h)
    (commA : ∀ i j, Function.Commute (g i).σ (g j).σ)
    (l : List I) (full : ∀ i, p i ∈ l)
    (inRange : ∀ x ∈ V, ∃ y, run d l y = x) :
    ∃ y : V → K, (∀ i x, (v i).e (y x) = (v i).b x) ∧
      (∀ x, y x ^ 2 = Y.y x ^ 2) ∧
      (∀ x t, y x * y t = y (x+t) * Y.correction x t) := by
  have one : ∀ i, ∀ x ∈ V, ∃ y, (g i).diff y = x := by
    intro i x hx
    obtain ⟨z,hz⟩ := inRange x hx
    rw [← atPlace, ← hz]
    exact factor d h (full i) z
  have two : ∀ i j, p i ≠ p j → ∀ x ∈ V, ∃ y, (g i).diff ((g j).diff y) = x := by
    intro i j hij x hx
    obtain ⟨z,hz⟩ := inRange x hx
    rw [← atPlace, ← atPlace, ← hz]
    exact factors d h (full i) (full j) hij z
  obtain ⟨f,hf,_⟩ := simultaneous v g p V base sameH sameA commH commA one two
  exact orient v V f hf

end Factors

#print axioms Branch.bit_add
#print axioms Lift.defect
#print axioms Lift.same
#print axioms Lift.cocycle
#print axioms Lift.pair
#print axioms simultaneous
#print axioms orient
#print axioms factors
#print axioms aligned
end
end FirstPrimes.FrobeniusDefect
