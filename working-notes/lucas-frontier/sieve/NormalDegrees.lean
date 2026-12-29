import NormalMain

/-! Both degree constraints are attained. The top coefficients are
consecutive determinants from the same table as the order of contact. -/
namespace FirstPrimes.Normal
open Polynomial Matrix Finset
noncomputable section

theorem A_top (f : Series) (a b : ℕ) :
    (A f a b).coeff a = (-1:ℚ)^b * (block f a (b+1)).det := by
  rw [A,jet_coeff,if_pos le_rfl,convolution _ _ _ _ _ le_rfl,det_succ_row_zero,mul_sum]
  apply sum_congr rfl
  intro j _
  have sub : (block f a (b+1)).submatrix Fin.succ j.succAbove = minorMatrix f a b j := by
    ext i l
    simp only [minorMatrix,submatrix_apply,block,of_apply,Fin.val_succ,Fin.coe_castSucc]
    rw [← add_assoc,Nat.add_right_comm a]
  rw [sub,B_coeff,signedMinor,pow_add]
  simp only [block,of_apply,Fin.val_zero,Nat.add_zero]
  ring

theorem B_top (f : Series) (a b : ℕ) :
    (B f a b).coeff b = (block f (a+1) b).det := by
  have sub : minorMatrix f a b (Fin.last b) = block f (a+1) b := by
    rw [minorMatrix,Fin.succAbove_last]
    rfl
  change (B f a b).coeff ((Fin.last b):ℕ) = _
  rw [B_coeff,signedMinor,sub,Fin.val_last,← two_mul,pow_mul]
  norm_num

theorem exact_degrees (f : Series) (h : NormalTable f) (a b : ℕ) :
    (A f a b).natDegree = a ∧ (B f a b).natDegree = b := by
  constructor
  · refine le_antisymm (A_degree _ _ _) (le_natDegree_of_ne_zero ?_)
    rw [A_top]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (h _ _)
  · refine le_antisymm (B_degree _ _ _) (le_natDegree_of_ne_zero ?_)
    rw [B_top]
    exact h _ _

theorem canonical_degrees (F : Integral) (hu : PowerSeries.coeff 0 F = 1) (p q : ℕ)
    (hq : 0 < q) (r : ℕ) [Fact r.Prime] (hd : r ∣ q)
    (hc : ¬(r:ℤ) ∣ (p:ℤ)*PowerSeries.coeff 1 F) (a b : ℕ) :
    let f := rationalPower F p q
    (A f a b).natDegree = a ∧ (B f a b).natDegree = b :=
  exact_degrees _ (fun s k => (canonical_valuation F hu p q hq r hd hc s k).1) a b

end
end FirstPrimes.Normal
#print axioms FirstPrimes.Normal.A_top
#print axioms FirstPrimes.Normal.B_top
#print axioms FirstPrimes.Normal.canonical_degrees
