import LatticeRadical
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-! Integral odd radicals in the cyclotomic order via quadratic Gauss sums.
Every odd divisor of the level is allowed, including repeated factors.
Ian Doxsee used Astra 6.3 extensively. -/
namespace LatticeRoots
open Finset FirstPrimes FirstPrimes.LatticeRows FirstPrimes.SplitFamilies

variable {A R : Type} [CommRing A] [CommRing R] [IsDomain A] [CharZero A] [CharP R 2]
    {S t i : A} {M D₀ e : ℕ}

omit [CharZero A] in
/-- The signs in the character disappear on reduction, leaving the sum of
the nontrivial powers of the root. No reducedness hypothesis on R is needed. -/
theorem gauss_digit (π : A →+* R) {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F A} (hψ : ψ ≠ 1) :
    π (gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom A)) ψ) = 1 := by
  let χ := (quadraticChar F).ringHomComp (Int.castRingHom A)
  have h (x : F) : π (χ x * ψ x) + (if x=0 then 1 else 0) = π (ψ x) := by
    by_cases hx : x=0
    · subst x; simp [χ,AddChar.map_zero_eq_one]
    rw [if_neg hx,add_zero,map_mul]
    unfold χ
    rcases quadraticChar_dichotomy hx with h|h <;>
      simp [MulChar.ringHomComp_apply,h,CharTwo.neg_eq]
  have eq := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun x _ => h x)
  rw [sum_add_distrib,←map_sum,←map_sum,AddChar.sum_eq_zero_of_ne_one hψ,map_zero] at eq
  simp only [sum_ite_eq',mem_univ,if_true] at eq
  exact (eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)

omit [IsDomain A] [CharZero A] in
/-- Twisting by the inverse additive character computes conjugation. -/
theorem gauss_bar (bar : A →+* A) {p : ℕ} [Fact p.Prime]
    (ht : IsPrimitiveRoot t p) (it : bar t*t=1) :
    let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom A)
    let ψ := AddChar.zmodChar p ht.pow_eq_one
    χ (-1) * bar (gaussSum χ ψ) = gaussSum χ ψ := by
  intro χ ψ
  have ic (x : ZMod p) : bar (χ x) = χ x := by simp [χ]
  have ia (x : ZMod p) : bar (ψ x) = ψ⁻¹ x := by
    have h : ψ⁻¹ x*ψ x=1 := by
      rw [AddChar.inv_apply,←AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one]
    apply (isUnit_of_dvd_one (a := ψ x) ⟨ψ⁻¹ x,h.symm.trans (mul_comm _ _)⟩).mul_left_inj.mp
    rw [h]
    exact inverse_pow it x.val
  have g : bar (gaussSum χ ψ) = gaussSum χ ψ⁻¹ := by
    unfold gaussSum
    rw [map_sum]
    exact sum_congr rfl fun x _ => by rw [map_mul,ic,ia]
  rw [g]
  exact mul_gaussSum_inv_eq_gaussSum χ ψ

/-- Convert either sign of the prime Gauss sum to a fixed element with
square p. For the negative sign use a square root of -1. -/
theorem prime_radical (π : A →+* R) (bar : A →+* A)
    (si : i^2= -1) (bi : bar i= -i) {p : ℕ} (hp : Nat.Prime p)
    (op : Odd p) (ht : IsPrimitiveRoot t p) (it : bar t*t=1) :
    ∃ c : A, c^2=(p:A) ∧ bar c=c ∧ π c=(if p%4=3 then π i else 1) := by
  letI := Fact.mk hp
  have ch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n];have := Nat.odd_iff.mp op;omega
  let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom A)
  let ψ := AddChar.zmodChar p ht.pow_eq_one
  have nx : χ ≠ 1 := by
    obtain ⟨x,hx⟩ := quadraticChar_exists_neg_one' ch
    refine MulChar.ne_one_iff.mpr ⟨x,?_⟩
    simp only [χ,MulChar.ringHomComp_apply,hx,map_neg,map_one]
    norm_num
  have np : ψ ≠ 1 := by
    apply (AddChar.zmod_char_ne_one_iff p ψ).mpr
    simpa only [ψ,AddChar.zmodChar_apply,ZMod.val_one,pow_one] using ht.ne_one hp.one_lt
  let g := gaussSum χ ψ
  have hg : g^2=χ (-1)*(p:A) := by
    conv => rhs; rhs; rw [←ZMod.card p]
    exact gaussSum_sq nx ((quadraticChar_isQuadratic _).comp _)
      (AddChar.zmodChar_primitive_of_primitive_root p ht)
  have bg : χ (-1)*bar g=g := gauss_bar bar ht it
  have rg : π g=1 := gauss_digit π np
  have val : χ (-1) = (Int.castRingHom A) (ZMod.χ₄ p) := by
    rw [show χ (-1) = (Int.castRingHom A) (quadraticChar (ZMod p) (-1)) by rfl,
      quadraticChar_neg_one ch,ZMod.card]
  by_cases e : p%4=3
  · rw [ZMod.χ₄_nat_three_mod_four e,map_neg (Int.castRingHom A),map_one (Int.castRingHom A)] at val
    rw [val,neg_one_mul] at hg bg
    refine ⟨i*g,?_,?_,?_⟩
    · rw [mul_pow,si,hg,neg_mul_neg,one_mul]
    · rw [map_mul,bi,neg_mul,←mul_neg,bg]
    · rw [map_mul,rg,mul_one,if_pos e]
  · have u : p%4=1 := by have := Nat.odd_iff.mp op;omega
    rw [ZMod.χ₄_nat_one_mod_four u,map_one (Int.castRingHom A)] at val
    rw [val,one_mul] at hg bg
    exact ⟨g,hg,bg,by rw [if_neg e,rg]⟩

omit [CharZero A] [IsDomain A] in
private theorem digit_product (π : A →+* R) (si : i^2= -1)
    (x y : ℕ) (ox : Odd x) (oy : Odd y) :
    (if x%4=3 then π i else 1) * (if y%4=3 then π i else 1) =
    (if (x*y)%4=3 then π i else 1) := by
  have e : π i * π i = 1 := by rw [←sq,←map_pow,si,map_neg,map_one,CharTwo.neg_eq]
  have u : x%4=1 ∨ x%4=3 := by have := Nat.odd_iff.mp ox;omega
  have v : y%4=1 ∨ y%4=3 := by have := Nat.odd_iff.mp oy;omega
  rw [Nat.mul_mod]
  rcases u with u|u <;> rcases v with v|v <;> norm_num [u,v,e]

/-- No squarefree assumption is required, since the output multiplies
also when factors share prime divisors. -/
theorem odd_radical (π : A →+* R) (bar : A →+* A)
    (si : i^2= -1) (bi : bar i= -i) (ht : IsPrimitiveRoot t M)
    (it : bar t*t=1) (om : Odd M) (dd : D₀ ∣ M) :
    ∃ c : A, c^2=(D₀:A) ∧ bar c=c ∧ π c=(if D₀%4=3 then π i else 1) := by
  induction D₀ using Nat.recOnMul with
  | zero => exact (om.pos.ne' (zero_dvd_iff.mp dd)).elim
  | one => exact ⟨1,by simp⟩
  | prime p hp =>
    have h : IsPrimitiveRoot (t^(M/p)) p := ht.pow om.pos (Nat.div_mul_cancel dd).symm
    exact prime_radical π bar si bi hp (om.of_dvd_nat dd) h (inverse_pow it _)
  | mul x y hx hy =>
    have dx : x ∣ M := (dvd_mul_right x y).trans dd
    have dy : y ∣ M := (dvd_mul_left y x).trans dd
    obtain ⟨u,su,bu,ru⟩ := hx dx
    obtain ⟨v,sv,bv,rv⟩ := hy dy
    refine ⟨u*v,by rw [mul_pow,su,sv,Nat.cast_mul],by rw [map_mul,bu,bv],?_⟩
    rw [map_mul,ru,rv,digit_product π si x y (om.of_dvd_nat dx) (om.of_dvd_nat dy)]

theorem radical_general (π : A →+* R) (bar : A →+* A)
    (hS : IsPrimitiveRoot S (2*e)) (ht : IsPrimitiveRoot t M)
    (iS : bar S*S=1) (it : bar t*t=1)
    (om : Odd M) (dd : D₀ ∣ M)
    (he : 0<e) (de : 4 ∣ e) (double : Bool) :
    ∃ c : A, c^2 = (if double then 2 else 1)*(D₀:A) ∧ bar c=c ∧
      π c = (if double then (π S)^(e/4)+(π S)^(3*(e/4))
        else (π S)^(if decide (D₀%4=3) then e/2 else 0)) := by
  let r := S^(e/4)
  have sr : r^4 = -1 := by unfold r;rw [←pow_mul,Nat.div_mul_cancel de,minus hS he]
  obtain ⟨si,bi,d,b⟩ := quarter bar sr (inverse_pow iS _)
  obtain ⟨c,sc,bc,pc⟩ := odd_radical π bar si bi ht it om dd
  have r₂ : S^(e/2)=r^2 := by unfold r;rw [←pow_mul,show e/4*2=e/2 by omega]
  have r₃ : S^(3*(e/4))=r^3 := by rw [mul_comm 3,pow_mul]
  cases double
  · refine ⟨c,by simpa using sc,bc,?_⟩
    rw [pc]
    simp only [Bool.false_eq_true,if_false]
    simp only [decide_eq_true_eq]
    split
    · rw [←map_pow,r₂]
    · rw [pow_zero]
  · refine ⟨(r-r^3)*c,?_,?_,?_⟩
    · rw [mul_pow,d,sc];rfl
    · rw [map_mul,b,bc]
    have x : π (r-r^3) * π (r^2) = π (r-r^3) := by
      rw [←map_mul,show (r-r^3)*r^2 = r^3+r by linear_combination -r*sr,
        map_add,map_sub,CharTwo.sub_eq_add,add_comm]
    simp only [if_true,←map_pow,r₃]
    rw [map_mul,pc]
    split
    · rw [x,map_sub,CharTwo.sub_eq_add]
    · rw [mul_one,map_sub,CharTwo.sub_eq_add]

/-- Include the odd square multiplier, which disappears on reduction.
The same integral c works at all lifts, including inadmissible ones. -/
theorem coefficient_general {u : ℤ} (π : A →+* R) (bar : A →+* A)
    (hS : IsPrimitiveRoot S (2*e)) (ht : IsPrimitiveRoot t M)
    (iS : bar S*S=1) (it : bar t*t=1)
    (om : Odd M) (dd : D₀ ∣ M) (he : 0<e) (de : 4 ∣ e)
    (hu : Odd u) (double : Bool) (N : ℕ) :
    ∃ c : A, (2*c)^2 = (parameter D₀ double u : A) ∧ bar c=c ∧
      ∀ l j, π (c*Z S t M N l j) =
        X (π S) (π t) M N e double (decide (D₀%4=3)) l j := by
  obtain ⟨w,sw,bw,rw'⟩ := radical_general π bar hS ht iS it om dd he de double
  refine ⟨(u:A)*w,?_,by rw [map_mul,map_intCast,bw],?_⟩
  · rw [mul_pow,mul_pow,sw,parameter]
    split <;> push_cast <;> ring
  · have u₁ : (u:R) = 1 := by
      obtain ⟨v,hv⟩ := hu
      rw [hv,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,two_mul,
        CharTwo.add_self_eq_zero,zero_add]
    intro l j
    rw [Z,X,map_mul,map_mul,map_intCast,u₁,one_mul,rw',map_mul,map_pow,map_pow]
    ring

#print axioms prime_radical
#print axioms odd_radical
#print axioms radical_general
#print axioms coefficient_general
end LatticeRoots
