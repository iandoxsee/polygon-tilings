import GeneralData
import SampleSigns

/-! Negative Q uses two coprime squarefree parts, from −Q and the
discriminant. They multiply to the squarefree part required by the
trace argument. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.NegData
open FirstPrimes.SplitFamilies
variable {P Q : ℤ}

/-- The discriminant is one modulo four. Its odd squarefree part
therefore introduces no power of i into the reduced radical. -/
def Ready (P Q : ℤ) (D₀ : ℕ) (dbl : Bool) : Prop :=
  ∃ (dq dw : ℕ) (v z : ℤ), Odd v ∧ Odd z ∧ dw%4=1 ∧ D₀=dq*dw ∧
    -Q = parameter dq dbl v ∧ P^2-4*Q = (dw:ℤ)*z^2

theorem odd_square {x : ℤ} (odd : Odd x) : x^2 % 4 = 1 := by
  obtain ⟨y,e⟩ := odd
  rw [e,show (2*y+1)^2 = 4*(y^2+y)+1 by ring]
  omega

theorem abs_shape {D : ℤ} (pos : 0 < D) (one : D%4=1) :
    ∃ (dw : ℕ) (z : ℤ), Odd z ∧ Odd dw ∧ Squarefree dw ∧
      dw%4=1 ∧ D=(dw:ℤ)*z^2 := by
  obtain ⟨dw,z,prod,sf⟩ := Nat.sq_mul_squarefree D.toNat
  have odd : Odd D.toNat := Nat.odd_iff.mpr (by omega)
  have ⟨oz,od⟩ := Nat.odd_mul.mp (prod.symm ▸ odd : Odd (z^2*dw))
  have on := Nat.odd_iff.mp ((Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp oz)
  have o : Odd (z:ℤ) := Int.odd_iff.mpr (by omega)
  have e : D = (dw:ℤ)*(z:ℤ)^2 := by
    rw [←Int.toNat_of_nonneg pos.le,←prod]
    push_cast
    ring
  refine ⟨dw,z,o,od,sf,?_,e⟩
  rw [e,Int.mul_emod,odd_square o] at one
  omega

theorem shape (neg : Q < 0) (four : 4 ∣ Q) (sixteen : ¬16 ∣ Q) (co : P.gcd Q = 1) :
    ∃ (D₀ : ℕ) (dbl : Bool) (u : ℤ), Odd u ∧ Odd D₀ ∧ Squarefree D₀ ∧
      4*D₀ ≤ (Q*(P^2-4*Q)).natAbs ∧ -(Q*(P^2-4*Q)) = parameter D₀ dbl u ∧
      Ready P Q D₀ dbl := by
  have cop := Int.isCoprime_iff_gcd_eq_one.mpr co
  have op := Int.odd_iff.mpr (SplitReturn.odd_base cop four)
  have pos : 0 < P^2-4*Q := by have := sq_nonneg P; omega
  obtain ⟨dw,z,oz,ow,sw,mw,ew⟩ :=
    abs_shape pos (by have := odd_square op; omega)
  obtain ⟨dq,b,v,ov,oq,sq,le,eq⟩ :=
    GeneralData.shape_sharp (neg_pos.mpr neg) (by omega) (by omega)
  have d1 : (dq:ℤ) ∣ -Q := by
    rw [eq,parameter]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have d2 : (dw:ℤ) ∣ P^2-4*Q := by rw [ew]; exact dvd_mul_right _ _
  have cop' : IsCoprime (-Q) (P^2-4*Q) := by
    rw [sub_eq_add_neg,←neg_mul,mul_comm (-4:ℤ)]
    exact (cop.pow_left.symm.add_mul_left_right (-4)).neg_left
  have c : dq.Coprime dw := by
    have e := Int.isCoprime_iff_gcd_eq_one.mp
      ((cop'.of_isCoprime_of_dvd_left d1).of_isCoprime_of_dvd_right d2)
    rw [Int.gcd_eq_natAbs,Int.natAbs_natCast,Int.natAbs_natCast] at e
    exact e
  refine ⟨dq*dw,b,v*z,ov.mul oz,oq.mul ow,(Nat.squarefree_mul c).mpr ⟨sq,sw⟩,
    ?_,?_,dq,dw,v,z,ov,oz,mw,rfl,eq,ew⟩
  · rw [Int.natAbs_neg] at le
    rw [Int.natAbs_mul,←mul_assoc]
    exact Nat.mul_le_mul le (Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp d2))
  · rw [←neg_mul,eq,ew,parameter,parameter]
    push_cast
    ring

#print axioms shape
end FirstPrimes.NegData
