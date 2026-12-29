import FixedClasses
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Quantitative constraints on the two parts of an acting group.
An odd prime-power element already has a full orbit on the fixed space.
A high 2-power order forces a large Jordan block on the whole space. -/
namespace FirstPrimes.FixedOdd
open MulAction Module
variable {G H V : Type*} [Group G] [Group H] [AddCommGroup V]
    [DistribMulAction G V] [DistribMulAction H V] [SMulCommClass H G V]
    [Module (ZMod 2) V]

lemma iterates_fixed (g : G) (n : ℕ) (x : fixed H V) :
    (((restrict H V g)^n) x:V) = g^n • (x:V) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Module.End.one_apply,one_smul]
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,pow_succ' g,mul_smul,←ih]
    rfl

/-- An element of odd prime-power order has a full orbit on the
fixed space, even if the ambient acting group has even order. -/
theorem Classes.prime_power [Finite V] (A : Classes G V) (two : IsPGroup 2 H)
    {p k : ℕ} (prime : p.Prime) (odd : Odd p)
    (g : G) (ord : orderOf g = p^(k+1)) :
    p^(k+1) < 2 ^ finrank (ZMod 2) (fixed H V) := by
  letI : Fact p.Prime := ⟨prime⟩
  have nz : g^(p^k) ≠ 1 := by
    rw [ne_eq,← orderOf_dvd_iff_pow_eq_one,ord,Nat.pow_dvd_pow_iff_le_right prime.one_lt]
    omega
  have od : Odd (orderOf (g^(p^k))) :=
    Odd.of_dvd_nat (show Odd (orderOf g) by rw [ord]; exact odd.pow) (orderOf_pow_dvd _)
  have move : ∃ x : fixed H V, g^(p^k) • (x:V) ≠ (x:V) := by
    by_contra! bad
    exact nz (A.detect two _ od (fun v hv => bad ⟨v,hv⟩))
  obtain ⟨x,hx⟩ := move
  let f := restrict H V g
  have small : ¬ Function.IsPeriodicPt f (p^k) x := by
    intro h
    change (⇑f)^[p^k] x = x at h
    rw [← Module.End.pow_apply] at h
    exact hx ((iterates_fixed g _ x).symm.trans (congrArg Subtype.val h))
  have large : Function.IsPeriodicPt f (p^(k+1)) x := by
    change (⇑f)^[p^(k+1)] x = x
    rw [← Module.End.pow_apply]
    apply Subtype.ext
    rw [← ord,iterates_fixed,pow_orderOf_eq_one,one_smul]
  letI : Fintype (fixed H V) := Fintype.ofFinite _
  have b := Function.minimalPeriod_le_card (f:=f) (x:=x)
  rw [Function.minimalPeriod_eq_prime_pow small large,←Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K:=ZMod 2),Nat.card_zmod] at b
  apply lt_of_le_of_ne b
  intro eq
  cases h : finrank (ZMod 2) (fixed H V) with
  | zero =>
    rw [h,pow_zero] at eq
    exact (one_lt_pow₀ prime.one_lt (Nat.succ_ne_zero k)).ne' eq
  | succ n =>
    have o : Odd (p^(k+1)) := odd.pow
    rw [eq,h,pow_succ,Nat.odd_iff] at o
    omega

/-- An additive action on a binary vector space is automatically linear. -/
def action (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    [DistribMulAction G V] (g : G) : Module.End (ZMod 2) V :=
  (DistribMulAction.toAddMonoidHom V g).toZModLinearMap 2

lemma iterates (g : G) (n : ℕ) (x : V) :
    ((action V g)^n) x = g^n • x := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Module.End.one_apply,one_smul]
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,pow_succ' g,mul_smul,ih]
    rfl

lemma frobenius (f : Module.End (ZMod 2) V) (t : ℕ) :
    (f-1)^(2^t) = f^(2^t)-1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,pow_mul,ih,pow_mul,pow_two,pow_two]
    ext x
    simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,map_sub]
    have neg (y : V) : -y=y := neg_eq_of_add_eq_zero_right (binary y)
    simp only [sub_eq_add_neg,neg]
    rw [add_assoc,← add_assoc ((f ^ 2 ^ t) x), binary,zero_add]

lemma unipotent [Finite V] (f : Module.End (ZMod 2) V) (b k : ℕ)
    (torsion : f^(2^b)=1) (small : finrank (ZMod 2) V ≤ 2^k) : f^(2^k)=1 := by
  have nil : (f-1)^(2^b)=0 := by rw [frobenius,torsion,sub_self]
  have top := Module.End.ker_pow_le_ker_pow_finrank (f-1) (2^b)
  rw [nil,LinearMap.ker_zero,top_le_iff,LinearMap.ker_eq_top] at top
  have zero := pow_eq_zero_of_le small top
  rw [frobenius,sub_eq_zero] at zero
  exact zero

/-- In the application the dyadic action generator has order 2^(k+2)
modulo sign. Separation permits a kernel of exponent two. -/
theorem Classes.dyadic [Finite V] (A : Classes G V) (g : G) {k : ℕ}
    (ord : orderOf g = 2^(k+2)) : 2^k < finrank (ZMod 2) V := by
  by_contra! small
  have torsion : (action V g)^(2^(k+2))=1 := by
    ext x
    rw [iterates,←ord,pow_orderOf_eq_one,one_smul,Module.End.one_apply]
  have low := unipotent _ _ _ torsion small
  have ker := A.kernel (g^(2^k)) (fun x => by
    rw [← iterates,low, Module.End.one_apply])
  rw [← pow_mul,←pow_succ,←orderOf_dvd_iff_pow_eq_one,ord,
    Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)] at ker
  omega

#print axioms Classes.prime_power
#print axioms frobenius
#print axioms unipotent
#print axioms Classes.dyadic
end FirstPrimes.FixedOdd
