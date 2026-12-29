import NormalDenominator
import NormalPairs

/-! The missing column j fixes the total index of a minor at ab+j.
Keeping the j saves a full min(a,b) powers in a common multiplier. -/

namespace FirstPrimes.Normal
open Polynomial Matrix Finset
noncomputable section

def Clear (E : ℕ) (f : Series) := ∀ n, Whole ((E:ℚ)^n * PowerSeries.coeff n f)

theorem clear_root (F : Integral) (f : Series) (p q : ℕ)
    (h0 : PowerSeries.coeff 0 f = 1) (he : f^q=(liftSeries F)^p) :
    Clear (q^2) f := by
  intro n
  rw [Nat.cast_pow]
  exact clears_series _ _ _ _ h0 he n

theorem clear_term {E : ℕ} {f : Series} (hf : Clear E f) (i j : ℕ) :
    (E:ℚ)^j * (((E:ℚ)^(i-j) * term f i j).num:ℚ) = (E:ℚ)^i * term f i j := by
  by_cases h : j ≤ i
  · rw [term,if_pos h,(hf _).num,← mul_assoc,← pow_add,Nat.add_sub_of_le h]
  · simp [term,h]

/-- Sum of row indices minus sum of retained columns. -/
theorem index_sum (a b : ℕ) (j : Fin (b+1)) :
    (∑ i : Fin b, (a+1+(i:ℕ))) =
      (∑ i : Fin b, ((j.succAbove i):ℕ)) + (a*b+j) := by
  have h := Fin.sum_univ_succAbove (fun i : Fin (b+1) => (i:ℕ)) j
  rw [Fin.sum_univ_castSucc] at h
  simp only [Fin.coe_castSucc,Fin.val_last] at h
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_add,mul_one,
    Nat.mul_comm b a]
  omega

theorem clear_minor {E : ℕ} {f : Series} (hne : 0 < E) (hf : Clear E f)
    (a b : ℕ) (j : Fin (b+1)) :
    Whole ((E:ℚ)^(a*b+j) * (minorMatrix f a b j).det) := by
  let r (i : Fin b) := a+1+(i:ℕ)
  let c (i : Fin b) := ((j.succAbove i):ℕ)
  let M := minorMatrix f a b j
  let W : Matrix (Fin b) (Fin b) ℤ :=
    of fun i l => ((E:ℚ)^(r i-c l) * term f (r i) (c l)).num
  let φ := Int.castRingHom ℚ
  have eq : (∏ i : Fin b, (E:ℚ)^(c i)) * φ W.det =
      (∏ i : Fin b, (E:ℚ)^(r i)) * M.det := by
    rw [RingHom.map_det,← det_mul_row,← det_mul_column]
    congr 1
    ext i l
    exact clear_term hf (r i) (c l)
  rw [prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,show ∑ i, r i =
    (∑ i,c i) + (a*b+j) from index_sum a b j,pow_add,mul_assoc] at eq
  refine ⟨W.det,?_⟩
  exact mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hne.ne')) eq

theorem clear_B {E : ℕ} {f : Series} (hne : 0 < E) (hf : Clear E f) (a b j : ℕ) :
    Whole ((E:ℚ)^(a*b+j) * (B f a b).coeff j) := by
  by_cases hj : j ≤ b
  · let i : Fin (b+1) := ⟨j,by omega⟩
    rw [B_coeff f a b i,signedMinor,mul_left_comm]
    exact Whole.mul ⟨(-1:ℤ)^(b+(i:ℕ)), by push_cast; rfl⟩ (clear_minor hne hf a b i)
  · rw [coeff_eq_zero_of_natDegree_lt ((B_degree _ _ _).trans_lt (by omega)),mul_zero]
    exact Whole.zero

theorem clear_A {E : ℕ} {f : Series} (hne : 0 < E) (hf : Clear E f) (a b i : ℕ) :
    Whole ((E:ℚ)^(a*b+i) * (A f a b).coeff i) := by
  rw [A,jet_coeff]
  by_cases hi : i ≤ a
  · rw [if_pos hi,convolution _ _ _ _ _ hi,mul_sum]
    apply Whole.sum
    intro j _
    by_cases hj : (j:ℕ) ≤ i
    · rw [term,if_pos hj,show a*b+i = a*b+(j:ℕ)+(i-j) by omega,pow_add,mul_mul_mul_comm]
      exact (clear_B hne hf _ _ _).mul (hf _)
    · rw [term,if_neg hj,mul_zero,mul_zero]
      exact Whole.zero
  · rw [if_neg hi,mul_zero]
    exact Whole.zero

/-- Both polynomials are cleared by E^(ab+max(a,b)). -/
theorem common_multiplier {E : ℕ} {f : Series} (hne : 0 < E) (hf : Clear E f)
    (a b i : ℕ) :
    Whole ((E:ℚ)^(a*b+max a b) * (A f a b).coeff i) ∧
    Whole ((E:ℚ)^(a*b+max a b) * (B f a b).coeff i) := by
  by_cases hi : i ≤ max a b
  · rw [show a*b+max a b = (max a b-i)+(a*b+i) by omega,pow_add,mul_assoc,mul_assoc]
    exact ⟨Whole.scale _ _ (clear_A hne hf a b i),Whole.scale _ _ (clear_B hne hf a b i)⟩
  · rw [coeff_eq_zero_of_natDegree_lt ((A_degree _ _ _).trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt ((B_degree _ _ _).trans_lt (by omega)),mul_zero]
    exact ⟨Whole.zero,Whole.zero⟩

theorem square_multiplier (F : Integral) (f : Series) (h0 : PowerSeries.coeff 0 f = 1)
    (he : f^2=liftSeries F) (a b i : ℕ) :
    Whole ((4:ℚ)^(a*b+max a b) * (A f a b).coeff i) ∧
    Whole ((4:ℚ)^(a*b+max a b) * (B f a b).coeff i) := by
  have h : Clear 4 f := clear_root F f 1 2 h0 (by simpa using he)
  simpa using common_multiplier (by decide : 0 < 4) h a b i

end
end FirstPrimes.Normal
#print axioms FirstPrimes.Normal.index_sum
#print axioms FirstPrimes.Normal.clear_minor
#print axioms FirstPrimes.Normal.clear_B
#print axioms FirstPrimes.Normal.clear_A
#print axioms FirstPrimes.Normal.common_multiplier
#print axioms FirstPrimes.Normal.square_multiplier
