import HighData
import LatticeGauss

/-! The product of two real radicals has the required digit.
Only its square has to be identified, since the two possible signs
give exactly the same image on reduction modulo two.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.HighCoeff
open LatticeRoots FirstPrimes.LatticeRows FirstPrimes.SplitFamilies

variable {A R : Type} [CommRing A] [CommRing R] [IsDomain A] [CharZero A] [CharP R 2]
    {S t : A} {M D₀ e : ℕ} {P v : ℤ} {dbl : Bool}

theorem square_digit (π : A →+* R) {x y : A} (eq : (2*x)^2 = (2*y)^2) :
    π x = π y := by
  have h : (2:A) ≠ 0 := by norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with p|p
  · rw [mul_left_cancel₀ h p]
  · rw [←mul_neg] at p
    rw [mul_left_cancel₀ h p,map_neg,CharTwo.neg_eq]

theorem radicals (π : A →+* R) (bar : A →+* A)
    (hS : IsPrimitiveRoot S (2*e)) (ht : IsPrimitiveRoot t M)
    (iS : bar S*S=1) (it : bar t*t=1)
    (om : Odd M) (dd : D₀ ∣ M) (he : 0<e) (de : 4 ∣ e)
    (ready : HighData.Ready P v D₀ dbl) (N : ℕ) :
    ∃ w c : A, w^2=((P+2*v:ℤ):A) ∧ bar w=w ∧
      (2*c)^2=(v:A) ∧ bar c=c ∧
      ∀ l j, π (w*c*Z S t M N l j) =
        X (π S) (π t) M N e dbl (decide (D₀%4=3)) l j := by
  obtain ⟨dq,dw,u,z,ou,oz,rfl,eq,ew⟩ := ready
  have dqM := (dvd_mul_right dq dw).trans dd
  have dwM := (dvd_mul_left dw dq).trans dd
  let r := S^(e/4)
  have sr : r^4 = -1 := by unfold r;rw [←pow_mul,Nat.div_mul_cancel de,minus hS he]
  obtain ⟨si,bi,_,_⟩ := quarter bar sr (inverse_pow iS _)
  obtain ⟨a,sa,ba,_⟩ := odd_radical π bar si bi ht it om dwM
  obtain ⟨c,sc,bc,_⟩ := coefficient_general π bar hS ht iS it om dqM he de ou dbl N
  obtain ⟨b,sb,_,row⟩ := coefficient_general π bar hS ht iS it om dd he de (ou.mul oz) dbl N
  have same : π (a*(z:A)*c) = π b := by
    apply square_digit
    rw [show 2*(a*(z:A)*c) = a*(z:A)*(2*c) by ring,mul_pow,mul_pow,sa,sc,sb,
      parameter,parameter]
    split <;> push_cast <;> ring
  refine ⟨a*(z:A),c,?_,?_,?_,bc,?_⟩
  · rw [ew,mul_pow,sa]; push_cast; rfl
  · rw [map_mul,ba,map_intCast]
  · rw [sc,eq]
  · intro l j
    rw [map_mul,same,←map_mul,row]

#print axioms radicals
end FirstPrimes.HighCoeff
