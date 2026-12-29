import NormalValuation
import PadeDet
import Mathlib.Algebra.Polynomial.BigOperators

/-! From nonsingular blocks to the entire Padé table using signed minors.
A formal series enters only through its Taylor polynomials of sufficient length. -/

namespace FirstPrimes.Normal
open Polynomial Finset Matrix
noncomputable section

def jet (a : ℕ) (g : ℕ → ℚ) : ℚ[X] :=
  ∑ i ∈ range (a+1), C (g i)*X^i

theorem jet_coeff (a : ℕ) (g : ℕ → ℚ) (i : ℕ) :
    (jet a g).coeff i = if i ≤ a then g i else 0 := by
  unfold jet
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow,sum_ite_eq,mem_range,Nat.lt_succ_iff]

theorem jet_degree (a : ℕ) (g : ℕ → ℚ) : (jet a g).natDegree ≤ a := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j h
  rw [jet_coeff,if_neg (by omega)]

def G (f : Series) (N : ℕ) : ℚ[X] := jet N (fun i => PowerSeries.coeff i f)

def minorMatrix (f : Series) (a b : ℕ) (j : Fin (b+1)) :=
  (block f (a+1) (b+1)).submatrix Fin.castSucc j.succAbove

def signedMinor (f : Series) (a b : ℕ) (j : Fin (b+1)) :=
  (-1:ℚ)^(b+(j:ℕ)) * (minorMatrix f a b j).det

def B (f : Series) (a b : ℕ) : ℚ[X] :=
  jet b (fun j => if hj : j < b+1 then signedMinor f a b ⟨j,hj⟩ else 0)

def A (f : Series) (a b : ℕ) : ℚ[X] := jet a (B f a b * G f a).coeff

theorem B_degree (f : Series) (a b : ℕ) : (B f a b).natDegree ≤ b := jet_degree _ _
theorem A_degree (f : Series) (a b : ℕ) : (A f a b).natDegree ≤ a := jet_degree _ _

theorem B_coeff (f : Series) (a b : ℕ) (j : Fin (b+1)) :
    (B f a b).coeff (j:ℕ) = signedMinor f a b j := by
  rw [B,jet_coeff,if_pos (by omega),dif_pos j.isLt]

theorem B_zero (f : Series) (a b : ℕ) :
    (B f a b).coeff 0 = (-1:ℚ)^b * (block f a b).det := by
  have h : minorMatrix f a b 0 = block f a b := by
    ext i j
    simp only [minorMatrix,block,submatrix_apply,of_apply,Fin.succAbove_zero,Fin.val_succ,
      Fin.coe_castSucc,term]
    simp only [show a+1+(i:ℕ)=a+i+1 by omega,Nat.succ_sub_succ,Nat.succ_le_succ_iff]
  change (B f a b).coeff ((0:Fin (b+1)):ℕ) = _
  rw [B_coeff,signedMinor,h,Fin.val_zero,add_zero]

/-- The k-th coefficient of B times the series as a sum over columns.
Negative indices contribute zero even when k < b. -/
theorem convolution (f : Series) (a b N k : ℕ) (hk : k ≤ N) :
    (B f a b * G f N).coeff k =
      ∑ j : Fin (b+1), (B f a b).coeff (j:ℕ) * term f k j := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j l => (B f a b).coeff j * (G f N).coeff l)]
  let w := fun j => (B f a b).coeff j * term f k j
  have ha : (∑ j ∈ range k.succ, (B f a b).coeff j * (G f N).coeff (k-j)) =
      ∑ j ∈ range (k+1), w j := by
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    unfold w
    rw [G,jet_coeff,if_pos (by omega),term,if_pos (by omega)]
  rw [ha,Fin.sum_univ_eq_sum_range w]
  rcases le_total k b with h | h
  · refine sum_subset (range_mono (by omega)) ?_
    intro j _ hj
    rw [mem_range] at hj
    unfold w
    rw [term,if_neg (by omega),mul_zero]
  · symm
    refine sum_subset (range_mono (by omega)) ?_
    intro j _ hj
    rw [mem_range] at hj
    unfold w
    rw [coeff_eq_zero_of_natDegree_lt ((B_degree _ _ _).trans_lt (by omega)),zero_mul]

def atRow (f : Series) (a b k : ℕ) :=
  (block f (a+1) (b+1)).updateRow (Fin.last b) (fun j => term f k j)

/-- Expanding along a variable final row computes every coefficient. -/
theorem last_row (f : Series) (a b N k : ℕ) (hk : k ≤ N) :
    (B f a b * G f N).coeff k = (atRow f a b k).det := by
  rw [convolution _ _ _ _ _ hk,det_succ_row _ (Fin.last b)]
  apply sum_congr rfl
  intro j _
  have sub : (atRow f a b k).submatrix (Fin.last b).succAbove j.succAbove =
      minorMatrix f a b j := by
    ext x y
    rw [Fin.succAbove_last,atRow,submatrix_apply,updateRow_ne (Fin.castSucc_ne_last _)]
    rfl
  rw [sub,B_coeff,signedMinor,atRow,updateRow_self,Fin.val_last]
  ring

theorem repeated_row (f : Series) (a b k : ℕ) (lo : a < k) (hi : k ≤ a+b) :
    (atRow f a b k).det = 0 := by
  let i : Fin b := ⟨k-(a+1),by omega⟩
  apply det_zero_of_row_eq (Fin.castSucc_ne_last i)
  rw [atRow,updateRow_ne (Fin.castSucc_ne_last _),updateRow_self]
  funext j
  change term f (a+1+(i:ℕ)) j = _
  rw [show a+1+(i:ℕ)=k by unfold i;dsimp;omega]

theorem restored_row (f : Series) (a b : ℕ) :
    atRow f a b (a+b+1) = block f (a+1) (b+1) := by
  have h : (fun j : Fin (b+1) => term f (a+b+1) j) =
      block f (a+1) (b+1) (Fin.last b) := by
    funext j
    simp only [block,of_apply,Fin.val_last]
    rw [show a+1+b=a+b+1 by omega]
  rw [atRow,h,updateRow_eq_self]

theorem matched (f : Series) (a b N k : ℕ) (hk : k ≤ a+b) (hn : k ≤ N) :
    (A f a b - B f a b * G f N).coeff k = 0 := by
  rw [coeff_sub,A,jet_coeff,last_row _ _ _ _ _ hn]
  split
  · rename_i le
    rw [last_row _ _ _ _ _ le,sub_self]
  · rw [repeated_row _ _ _ _ (by omega) hk,sub_self]

theorem next_coeff (f : Series) (a b N : ℕ) (hn : a+b+1 ≤ N) :
    (A f a b - B f a b * G f N).coeff (a+b+1) = -(block f (a+1) (b+1)).det := by
  rw [coeff_sub,A,jet_coeff,if_neg (by omega),last_row _ _ _ _ _ hn,restored_row,zero_sub]

def NormalTable (f : Series) : Prop := ∀ s k, (block f s k).det ≠ 0

theorem exact_order (f : Series) (h : NormalTable f) (a b N : ℕ) (hn : a+b+1 ≤ N) :
    (B f a b).coeff 0 ≠ 0 ∧
    (∀ i < a+b+1, (A f a b - B f a b * G f N).coeff i = 0) ∧
    (A f a b - B f a b * G f N).coeff (a+b+1) ≠ 0 := by
  rw [B_zero,next_coeff f a b N hn]
  exact ⟨mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (h a b),
    fun i hi => matched _ _ _ _ _ (by omega) (by omega),neg_ne_zero.mpr (h _ _)⟩

theorem adjacent {K : Type*} [Field K] [CharZero K] (f : Series) (h : NormalTable f)
    (a b : ℕ) (x y : K) (hx : x ≠ 0)
    (hi : (A f (a+1) (b+1)).eval₂ (Rat.castHom K) x =
      y * (B f (a+1) (b+1)).eval₂ (Rat.castHom K) x)
    (lo : (A f a b).eval₂ (Rat.castHom K) x =
      y * (B f a b).eval₂ (Rat.castHom K) x) : False := by
  let m := a+b+1
  apply PadeDet.incompatible (m:=m) (G:=G f m) _ Rat.cast_injective x y hx _ _ _ _ _ _ hi lo
  · intro i hi'
    exact matched _ _ _ _ _ (by unfold m at hi';omega) hi'
  · exact (exact_order f h a b m le_rfl).2.1
  · exact (exact_order f h a b m le_rfl).2.2
  · rw [B_zero]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (h _ _)
  · exact (Nat.add_le_add (A_degree _ _ _) (B_degree _ _ _)).trans (by unfold m;omega)
  · exact (Nat.add_le_add (A_degree _ _ _) (B_degree _ _ _)).trans (by unfold m;omega)

theorem normal_table (F : Integral) (f : Series) (p q : ℕ)
    (hu : PowerSeries.coeff 0 F = 1) (h0 : PowerSeries.coeff 0 f = 1)
    (he : f^q=(liftSeries F)^p) (hq : 0 < q) (r : ℕ) [Fact r.Prime]
    (hd : r ∣ q) (hc : ¬(r:ℤ) ∣ (p:ℤ)*PowerSeries.coeff 1 F) :
    NormalTable f :=
  fun s k => (exact_valuation F f p q hu h0 he hq hd hc s k).1

theorem normal_square (F : Integral) (f : Series)
    (hu : PowerSeries.coeff 0 F = 1) (h0 : PowerSeries.coeff 0 f = 1)
    (he : f^2=liftSeries F) (odd : Odd (PowerSeries.coeff 1 F)) : NormalTable f :=
  fun s k => (square_valuation F f hu h0 he odd s k).1

end
end FirstPrimes.Normal
#print axioms FirstPrimes.Normal.normal_table
#print axioms FirstPrimes.Normal.normal_square
#print axioms FirstPrimes.Normal.last_row
#print axioms FirstPrimes.Normal.exact_order
#print axioms FirstPrimes.Normal.adjacent
