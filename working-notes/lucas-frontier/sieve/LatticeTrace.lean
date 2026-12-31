import Mathlib.Tactic.LinearCombination
import LatticeIdeal
import LatticeTransfer

/-! An integral trace-one element lets us transport linear functionals
through a quadratic order, without choosing a generator of the different.
Ian Doxsee used Astra 6.3 extensively. -/
noncomputable section
namespace LatticeTrace
open Module LatticeIdeal FirstPrimes.LatticeDigit
variable {F A k R : Type} [CommRing F] [CommRing A] [CommRing k] [CommRing R]

structure Extension (F A : Type) [CommRing F] [CommRing A] where
  i : F →+* A
  inj : Function.Injective i
  bar : A →+* A
  fixed : ∀ z, bar (i z) = i z
  tr : A →+ F
  trace : ∀ x, i (tr x) = x + bar x
  η : A
  one : η + bar η = 1

variable (E : Extension F A)

theorem Extension.scale (a : F) (x : A) :
    E.tr (E.i a * x) = a * E.tr x := by
  apply E.inj
  rw [E.trace,map_mul E.i,E.trace,map_mul E.bar,E.fixed,mul_add]

theorem Extension.trace_one (a : F) :
    E.tr (E.η * E.i a) = a := by
  apply E.inj
  rw [E.trace,map_mul E.bar,E.fixed,← add_mul,E.one,one_mul]

/-- Any binary functional lifts by choosing values on an integral basis. -/
theorem represent {n : ℕ} (b : Basis (Fin n) ℤ F)
    {L : F →ₗ[ℤ] ℤ} (perf : Function.Bijective (B L)) (f : F →+ ZMod 2) :
    ∃ u : F, ∀ x, (L (u*x) : ZMod 2) = f x := by
  let g := fun j => ((f (b j)).val : ℤ)
  obtain ⟨u,h⟩ := perf.2 (b.constr ℤ g)
  refine ⟨u,fun x => ?_⟩
  change ((B L u x : ℤ) : ZMod 2) = _
  rw [h, ← b.sum_repr x, map_sum, Int.cast_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, b.constr_basis, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul]
  simp only [g, Int.cast_id, Int.cast_natCast,ZMod.natCast_zmod_val]

variable [CharP R 2] {C : Coordinates k R} (T : C.Lift A)

omit [CharP R 2] in
theorem perfect (C : Coordinates k R) {x : R} (h : ∀ y, C.L (x*y) = 0) :
    x = 0 := by
  have co (i : ℕ) (hi : i < C.b+C.b) : C.coeff x i = 0 := by
    apply C.perfect
    intro d
    rw [← C.read x i hi d,h]
  rw [C.expand x]
  apply Finset.sum_eq_zero
  intro i hi
  rw [co i (Finset.mem_range.mp hi),map_zero,zero_mul]

theorem decompose (x : A) :
    T.π x = T.π (E.bar E.η * E.i (E.tr x)) + T.π (E.i (E.tr (E.η*x))) := by
  rw [E.trace,E.trace,map_mul E.bar,← map_add]
  have h : E.bar E.η*(x+E.bar x) + (E.η*x + E.bar E.η*E.bar x) =
      E.bar E.η*E.bar x + E.bar E.η*E.bar x + x := by
    linear_combination x * E.one
  rw [h,map_add,map_add,CharTwo.add_self_eq_zero,zero_add]

/-- The same weight works for all real twists, even for a nonreduced
binary ring. -/
theorem multiplier [Finite R] {n : ℕ} (b : Basis (Fin n) ℤ F)
    {L : F →ₗ[ℤ] ℤ} (perf : Function.Bijective (B L)) :
    ∃ W : R, IsUnit W ∧ ∀ x : A, C.L (W*T.π x) = (L (E.tr x) : ZMod 2) := by
  let f (z : A) : F →+ ZMod 2 :=
    { toFun := fun a => C.L (T.π (z*E.i a))
      map_zero' := by simp
      map_add' := by intros; simp [mul_add] }
  obtain ⟨u,hu⟩ := represent b perf (f (E.bar E.η))
  obtain ⟨v,hv⟩ := represent b perf (f 1)
  let D := E.i u + E.i v * E.η
  have rep (x : A) : (L (E.tr (D*x)) : ZMod 2) = C.L (T.π x) := by
    unfold D
    rw [add_mul, mul_assoc, map_add, E.scale, E.scale, map_add, Int.cast_add, hu, hv]
    change C.L (T.π (E.bar E.η * E.i (E.tr x))) + C.L (T.π (1*E.i (E.tr (E.η*x)))) = _
    rw [one_mul,← map_add, ← decompose E T]
  have kill (x : R) (hx : T.π D*x = 0) : x = 0 := by
    apply perfect C
    intro y
    obtain ⟨a,rfl⟩ := T.onto x
    obtain ⟨b',rfl⟩ := T.onto y
    obtain ⟨t,ht⟩ := T.kernel (D*(a*b')) (by rw [map_mul,map_mul,← mul_assoc,hx,zero_mul])
    rw [← map_mul T.π, ← rep,ht,two_mul,map_add,map_add,Int.cast_add,CharTwo.add_self_eq_zero]
  have inj : Function.Injective (fun x => T.π D * x) :=
    fun x y h => sub_eq_zero.mp (kill (x-y) (by rw [mul_sub, sub_eq_zero]; exact h))
  obtain ⟨W,hW⟩ := Finite.surjective_of_injective inj 1
  change T.π D * W = 1 at hW
  refine ⟨W,isUnit_of_mul_isUnit_right (x:=T.π D) (by rw [hW]; exact isUnit_one),?_⟩
  intro x
  obtain ⟨w,rfl⟩ := T.onto W
  obtain ⟨t,ht⟩ := T.kernel (D*(w*x)-x) (by
    rw [map_sub,map_mul,map_mul,← mul_assoc,hW,one_mul,sub_self])
  rw [← map_mul T.π,← rep,sub_eq_iff_eq_add.mp ht,two_mul,map_add,map_add,map_add,map_add,
    Int.cast_add,Int.cast_add,CharTwo.add_self_eq_zero,zero_add]

end LatticeTrace
#print axioms LatticeTrace.multiplier
