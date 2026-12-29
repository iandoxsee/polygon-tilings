import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-! Odd symmetries detected by the fixed points of a commuting 2-group.
The sole hypothesis on coefficients is that the finite additive group
has exponent dividing two. No dimension, orbit-size or linearity hypothesis
on the fixed points is needed. -/
namespace FirstPrimes.FixedOdd
open MulAction
variable {V G H : Type*} [AddCommGroup V] [Group G] [Group H]
  [DistribMulAction G V] [DistribMulAction H V] [SMulCommClass H G V]

/-- An odd-order element fixes every vector fixed
by its square. -/
lemma odd_fixed (u : G) (x : V) (od : Odd (orderOf u))
    (h : u^2 • x = x) : u • x = x := by
  have all (n : ℕ) : (u^2)^n • x = x := by
    induction n with
    | zero => rw [pow_zero,one_smul]
    | succ n ih => rw [pow_succ,mul_smul,h,ih]
  obtain ⟨k,hk⟩ := od
  have e : u ^ orderOf u • x = x := by rw [pow_orderOf_eq_one,one_smul]
  rwa [hk,pow_succ',pow_mul,mul_smul,all] at e

/-- An odd-order action has no nonzero fixed displacement. -/
lemma no_displacement (binary : ∀ z : V, z+z=0) (u : G) (x : V)
    (od : Odd (orderOf u)) (h : u • (u • x - x) = u • x - x) :
    u • x - x = 0 := by
  apply sub_eq_zero.mpr
  apply odd_fixed u x od
  rw [pow_two,mul_smul]
  rw [smul_sub,sub_eq_iff_eq_add] at h
  rw [h,sub_add_eq_add_sub,binary,zero_sub]
  exact neg_eq_of_add_eq_zero_right (binary x)

/-- The image of u-1, as an additive subgroup. -/
def image (V : Type*) [AddCommGroup V] [DistribMulAction G V] (u : G) : AddSubgroup V :=
  AddMonoidHom.range
    (show V →+ V from
    { toFun := fun x => u • x - x
      map_zero' := by simp
      map_add' := fun x y => by rw [smul_add,add_sub_add_comm] })

lemma mem_image (u : G) (y : V) : y ∈ image V u ↔ ∃ x, u • x - x = y := by
  rfl

variable [Finite V]

/-- The main fixed-point theorem. If u acts trivially on H-invariants
and has odd order, it acts trivially everywhere. -/
theorem detect (binary : ∀ z : V, z+z=0) (two : IsPGroup 2 H)
    (u : G) (od : Odd (orderOf u))
    (trivial : ∀ v ∈ fixedPoints H V, u • v = v) (x : V) : u • x = x := by
  by_contra bad
  let W := image V u
  have stable (h : H) (v : W) : h • (v:V) ∈ W := by
    obtain ⟨w,hw⟩ := (mem_image u (v:V)).mp v.2
    exact (mem_image u _).mpr ⟨h • w,by rw [← hw,smul_sub,smul_comm h u w]⟩
  letI : SMul H W := ⟨fun h w => ⟨h • (w:V),stable h w⟩⟩
  letI : MulAction H W := Function.Injective.mulAction (M:=H) (fun x : W => (x:V)) Subtype.val_injective (fun _ _ => rfl)
  let y : W := ⟨u • x - x,(mem_image u _).mpr ⟨x,rfl⟩⟩
  have nz : y ≠ 0 := fun e => bad (sub_eq_zero.mp (congrArg Subtype.val e))
  have dv : 2 ∣ Nat.card W := by
    have eq : addOrderOf y = 2 := addOrderOf_eq_prime (by
      rw [two_nsmul]
      exact Subtype.ext (binary (y:V))) nz
    exact eq ▸ addOrderOf_dvd_natCard y
  have z : (0:W) ∈ fixedPoints H W :=
    mem_fixedPoints.mpr (fun h => Subtype.ext (smul_zero h : h • (0:V) = 0))
  obtain ⟨v,hv,ne⟩ := two.exists_fixed_point_of_prime_dvd_card_of_fixed_point W dv z
  have inv : (v:V) ∈ fixedPoints H V :=
    mem_fixedPoints.mpr (fun h => congrArg Subtype.val (mem_fixedPoints.mp hv h))
  have e := trivial _ inv
  obtain ⟨w,hw⟩ := (mem_image u (v:V)).mp v.2
  rw [← hw] at e
  apply ne
  exact Subtype.ext ((no_displacement binary u w od e).symm.trans hw)

#print axioms odd_fixed
#print axioms no_displacement
#print axioms detect
end FirstPrimes.FixedOdd
