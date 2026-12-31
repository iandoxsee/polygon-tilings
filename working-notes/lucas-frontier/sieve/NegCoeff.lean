import NegData
import LatticeGauss

/-! Two fixed- and anti-fixed radicals in the full cyclotomic order.
The odd discriminant contributes 1 after reduction. The imaginary
factor i interchanges the two possible monomial rows at valuation two.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.NegCoeff
open LatticeRoots FirstPrimes.LatticeRows FirstPrimes.SplitFamilies

variable {A R : Type} [CommRing A] [CommRing R] [IsDomain A] [CharZero A] [CharP R 2]
    {S t i w : A} {M D₀ e : ℕ} {P Q : ℤ} {dbl : Bool}

omit [CharP R 2] in
theorem half (π : A →+* R) (bar : A →+* A)
    (kernel : ∀ a, π a = 0 → ∃ v, a = 2*v) (bw : bar w=w) (pw : π w=1) :
    ∃ r : A, w=1+2*r ∧ bar r=r := by
  obtain ⟨r,hr⟩ := kernel (w-1) (by rw [map_sub,pw,map_one,sub_self])
  refine ⟨r,by linear_combination hr,?_⟩
  have z := congrArg bar hr
  rw [map_sub,map_mul,map_one,map_ofNat,bw,hr] at z
  exact mul_left_cancel₀ (by norm_num : (2:A) ≠ 0) z.symm

omit [IsDomain A] [CharZero A] in
theorem odd_one (π : A →+* R) {z : ℤ} (oz : Odd z) : π (z:A)=1 := by
  obtain ⟨v,hv⟩ := oz
  rw [map_intCast,hv,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,two_mul,
    CharTwo.add_self_eq_zero,zero_add]

omit [IsDomain A] [CharZero A] in
private theorem twist (π : A →+* R) (sr : (S^(e/4))^4 = -1)
    (de : 4 ∣ e) {dq dw : ℕ} (oq : Odd dq) (mw : dw%4=1) (b : Bool) :
    π ((S^(e/4))^2) *
      (if b then (π S)^(e/4)+(π S)^(3*(e/4))
         else (π S)^(if decide (dq%4=3) then e/2 else 0)) =
      (if b then (π S)^(e/4)+(π S)^(3*(e/4))
         else (π S)^(if decide ((dq*dw)%4=1) then e/2 else 0)) := by
  let r := S^(e/4)
  have r₂ : S^(e/2)=r^2 := by unfold r;rw [←pow_mul,show e/4*2=e/2 by omega]
  have r₃ : S^(3*(e/4))=r^3 := by rw [mul_comm 3,pow_mul]
  cases b
  · simp only [Bool.false_eq_true,if_false,decide_eq_true_eq,Nat.mul_mod dq dw,mw,
      mul_one,Nat.mod_mod]
    have h : dq%4=1 ∨ dq%4=3 := by have := Nat.odd_iff.mp oq; omega
    rcases h with h|h
    · simp only [h,show ¬ (1:ℕ)=3 by decide,if_false,if_true,pow_zero,mul_one,←map_pow,r₂]
      rfl
    · simp only [h,show ¬ (3:ℕ)=1 by decide,if_false,if_true,pow_zero,←map_pow,r₂]
      change π (r^2) * π (r^2) = 1
      rw [←map_mul,←pow_add,show 2+2=4 by decide,show r^4 = -1 from sr,
        map_neg,map_one,CharTwo.neg_eq]
  · simp only [if_true,←map_pow,r₃]
    change π (r^2) * (π r + π (r^3)) = π r + π (r^3)
    have u : r^2*(r-r^3)=r^3+r := by linear_combination -r*sr
    rw [←CharTwo.sub_eq_add,←map_sub,←map_mul,u,map_add,map_sub,CharTwo.sub_eq_add,add_comm]

theorem radicals (π : A →+* R) (bar : A →+* A)
    (hS : IsPrimitiveRoot S (2*e)) (ht : IsPrimitiveRoot t M)
    (iS : bar S*S=1) (it : bar t*t=1)
    (om : Odd M) (dd : D₀ ∣ M) (he : 0<e) (de : 4 ∣ e)
    (ready : NegData.Ready P Q D₀ dbl) (N : ℕ) :
    ∃ w c : A, w^2=((P^2-4*Q:ℤ):A) ∧ bar w=w ∧ π w=1 ∧
      (2*c)^2=(Q:A) ∧ bar c= -c ∧
      ∀ l j, π (c*Z S t M N l j) =
        X (π S) (π t) M N e dbl (decide (D₀%4=1)) l j := by
  obtain ⟨dq,dw,v,z,ov,oz,mw,rfl,eq,ew⟩ := ready
  have dqM := (dvd_mul_right dq dw).trans dd
  have dwM := (dvd_mul_left dw dq).trans dd
  let r := S^(e/4)
  have sr : r^4 = -1 := by unfold r;rw [←pow_mul,Nat.div_mul_cancel de,minus hS he]
  obtain ⟨si,bi,_,_⟩ := quarter bar sr (inverse_pow iS _)
  obtain ⟨a,sa,ba,pa⟩ := odd_radical π bar si bi ht it om dwM
  obtain ⟨b,sb,bb,pb⟩ := radical_general π bar hS ht iS it om dqM he de dbl
  refine ⟨a*(z:A),r^2*((v:A)*b),?_,?_,?_,?_,?_,?_⟩
  · rw [ew,mul_pow,sa]; push_cast; rfl
  · rw [map_mul,ba,map_intCast]
  · rw [map_mul,pa,mw,if_neg (by decide : ¬ (1:ℕ)=3),odd_one π oz,mul_one]
  · rw [mul_pow,mul_pow,mul_pow,si,sb,show Q = -parameter dq dbl v by rw [←eq,neg_neg],
      parameter]
    split <;> push_cast <;> ring
  · rw [map_mul,bi,map_mul,map_intCast,bb,neg_mul]
  · intro l j
    rw [Z,X,map_mul,map_mul,map_mul,odd_one π ov,one_mul,pb,
      twist π sr de (om.of_dvd_nat dqM) mw dbl,map_mul,map_pow,map_pow]
    ring

#print axioms radicals
#print axioms half
end FirstPrimes.NegCoeff
