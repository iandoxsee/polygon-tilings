import GeneralData
import SampleSigns

/-! Squarefree parts of the two positive factors v and P+2v
for Q=v². Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.HighData
open FirstPrimes.SplitFamilies
variable {P v : ℤ}

def Ready (P v : ℤ) (D₀ : ℕ) (dbl : Bool) : Prop :=
  ∃ (dq dw : ℕ) (u z : ℤ), Odd u ∧ Odd z ∧ D₀=dq*dw ∧
    v = parameter dq dbl u ∧ P+2*v = (dw:ℤ)*z^2

theorem abs_shape {D : ℤ} (pos : 0 < D) (odd : Odd D) :
    ∃ (dw : ℕ) (z : ℤ), Odd z ∧ Odd dw ∧ Squarefree dw ∧ D=(dw:ℤ)*z^2 := by
  obtain ⟨dw,z,prod,sf⟩ := Nat.sq_mul_squarefree D.toNat
  have onat : Odd D.toNat := Nat.odd_iff.mpr (by have := Int.odd_iff.mp odd; omega)
  have ⟨oz,od⟩ := Nat.odd_mul.mp (prod.symm ▸ onat : Odd (z^2*dw))
  have on := Nat.odd_iff.mp ((Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp oz)
  refine ⟨dw,z,Int.odd_iff.mpr (by omega),od,sf,?_⟩
  rw [←Int.toNat_of_nonneg pos.le,←prod]
  push_cast
  ring

theorem shape (pos : 0 < v) (four : 4 ∣ v) (sixteen : ¬16 ∣ v)
    (co : P.gcd v = 1) (big : 2*v<P) :
    ∃ (D₀ : ℕ) (dbl : Bool) (u : ℤ), Odd u ∧ Odd D₀ ∧ Squarefree D₀ ∧
      4*D₀ ≤ (v*(P+2*v)).natAbs ∧ v*(P+2*v) = parameter D₀ dbl u ∧
      Ready P v D₀ dbl := by
  have cop := Int.isCoprime_iff_gcd_eq_one.mpr co
  have op := SplitReturn.odd_base cop four
  have hp : 0 < P+2*v := by omega
  obtain ⟨dw,z,oz,ow,sw,ew⟩ := abs_shape hp (Int.odd_iff.mpr (by omega))
  obtain ⟨dq,b,u,ou,oq,sq,le,eq⟩ := GeneralData.shape_sharp pos four sixteen
  have d1 : (dq:ℤ) ∣ v := by
    rw [eq,parameter]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have d2 : (dw:ℤ) ∣ P+2*v := by rw [ew]; exact dvd_mul_right _ _
  have cop' : IsCoprime v (P+2*v) := by
    rw [mul_comm (2:ℤ)]
    exact cop.symm.add_mul_left_right 2
  have c : dq.Coprime dw := by
    have e := Int.isCoprime_iff_gcd_eq_one.mp
      ((cop'.of_isCoprime_of_dvd_left d1).of_isCoprime_of_dvd_right d2)
    rw [Int.gcd_eq_natAbs,Int.natAbs_natCast,Int.natAbs_natCast] at e
    exact e
  refine ⟨dq*dw,b,u*z,ou.mul oz,oq.mul ow,(Nat.squarefree_mul c).mpr ⟨sq,sw⟩,
    ?_,?_,dq,dw,u,z,ou,oz,rfl,eq,ew⟩
  · rw [Int.natAbs_mul,←mul_assoc]
    exact Nat.mul_le_mul le (Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp d2))
  · rw [ew,eq,parameter,parameter]
    push_cast
    ring

#print axioms shape
end FirstPrimes.HighData
