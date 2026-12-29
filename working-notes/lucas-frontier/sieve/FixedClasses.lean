import FixedOdd
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! The two-factor argument supplies separate classes w_g. Only its
diagonal cocycle law and separation of the identity are used here. -/
namespace FirstPrimes.FixedOdd
open MulAction Module
variable {G H V : Type*} [Group G] [Group H] [AddCommGroup V]
    [DistribMulAction G V] [DistribMulAction H V] [SMulCommClass H G V]

structure Classes (G V : Type*) [Group G] [AddCommGroup V] [DistribMulAction G V] where
  w : G → V
  diagonal : ∀ g : G, g • w g = w (g^2) + w g
  separate : ∀ g, w g = 0 → g = 1

theorem Classes.kernel (A : Classes G V) (g : G) (triv : ∀ x : V, g • x = x) :
    g^2 = 1 := by
  apply A.separate
  exact add_right_cancel ((A.diagonal g).symm.trans
    ((triv _).trans (zero_add _).symm))

variable [Module (ZMod 2) V]

theorem binary (x : V) : x+x=0 := by
  rw [← two_smul (ZMod 2),show (2:ZMod 2)=0 by decide,zero_smul]

/-- Fixed vectors form a binary subspace. -/
def fixed (H V : Type*) [Group H] [AddCommGroup V] [Module (ZMod 2) V]
    [DistribMulAction H V] : Submodule (ZMod 2) V where
  carrier := fixedPoints H V
  add_mem' := by
    intro x y hx hy
    apply mem_fixedPoints.mpr
    intro h
    rw [smul_add,mem_fixedPoints.mp hx h, mem_fixedPoints.mp hy h]
  zero_mem' := mem_fixedPoints.mpr (fun h => smul_zero h)
  smul_mem' := by
    intro c x hx
    apply mem_fixedPoints.mpr
    intro h
    change DistribMulAction.toAddMonoidHom V h (c • x) = c • x
    rw [ZMod.map_smul]
    exact congrArg (fun v : V => c • v) (mem_fixedPoints.mp hx h)

lemma preserve (g : G) (x : fixed H V) : g • (x:V) ∈ fixed H V := by
  apply mem_fixedPoints.mpr
  intro h
  rw [smul_comm h g,mem_fixedPoints.mp x.2 h]

/-- Restriction to the commuting group's fixed points. -/
def restrict (H V : Type*) [Group H] [AddCommGroup V] [Module (ZMod 2) V]
    [DistribMulAction G V] [DistribMulAction H V] [SMulCommClass H G V] (g : G) :
    Module.End (ZMod 2) (fixed H V) :=
  AddMonoidHom.toZModLinearMap 2
    (show fixed H V →+ fixed H V from
      { toFun := fun x => ⟨g • (x:V),preserve g x⟩
        map_zero' := Subtype.ext (smul_zero g : g • (0:V) = 0)
        map_add' := fun x y => Subtype.ext (smul_add g (x:V) (y:V)) })

variable [Finite V]

theorem Classes.detect (A : Classes G V) (two : IsPGroup 2 H) (g : G)
    (od : Odd (orderOf g)) (triv : ∀ v ∈ fixedPoints H V, g • v = v) : g = 1 := by
  have p := A.kernel g (FixedOdd.detect binary two g od triv)
  have dv : orderOf g ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr p
  have c := (Nat.coprime_two_right.mpr od).of_dvd_right dv
  exact orderOf_eq_one_iff.mp ((Nat.coprime_self _).mp c)

theorem Classes.injective (A : Classes G V) (two : IsPGroup 2 H) (od : Odd (Nat.card G)) :
    Function.Injective (restrict (G:=G) H V) := by
  intro g k eq
  apply inv_mul_eq_one.mp
  apply A.detect two (g⁻¹*k) (od.of_dvd_nat (orderOf_dvd_natCard _))
  intro v hv
  have step : g • v = k • v :=
    congrArg (fun f : Module.End (ZMod 2) (fixed H V) => (f ⟨v,hv⟩:V)) eq
  rw [mul_smul,←step,inv_smul_smul]

/-- An odd group bearing separating classes fits inside the endomorphisms
of the H-fixed space. -/
theorem Classes.rank_bound (A : Classes G V) (two : IsPGroup 2 H) (od : Odd (Nat.card G)) :
    Nat.card G ≤ 2 ^ (finrank (ZMod 2) (fixed H V))^2 := by
  let W := fixed H V
  letI : Finite (Module.End (ZMod 2) W) := Module.finite_of_finite (ZMod 2)
  have bound := Nat.card_le_card_of_injective _ (A.injective two od)
  change Nat.card G ≤ Nat.card (W →ₗ[ZMod 2] W) at bound
  rw [Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=W →ₗ[ZMod 2] W), Nat.card_zmod,
    Module.finrank_linearMap (ZMod 2) (ZMod 2),←pow_two] at bound
  exact bound

#print axioms Classes.kernel
#print axioms Classes.detect
#print axioms Classes.injective
#print axioms Classes.rank_bound
end FirstPrimes.FixedOdd
