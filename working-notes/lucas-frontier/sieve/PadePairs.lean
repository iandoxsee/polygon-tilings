import PadeCoefficients
import PadeDet
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Adjacent rational Padé approximations to the binomial series.
Only finitely many Taylor coefficients enter at each stage. -/

namespace FirstPrimes.PadeDet
open Polynomial Finset
noncomputable section

def cut (n : ℕ) (f : ℕ → ℚ) : ℚ[X] :=
  ∑ j ∈ range (n+1), C (f j)*X^j

theorem cut_coeff (n : ℕ) (f : ℕ → ℚ) (k : ℕ) :
    (cut n f).coeff k = if k ≤ n then f k else 0 := by
  unfold cut
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow,sum_ite_eq,mem_range,Nat.lt_succ_iff]

theorem cut_degree (n : ℕ) (f : ℕ → ℚ) : (cut n f).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [cut_coeff,if_neg (by omega)]

def G (N : ℕ) := cut N c
def B (a b : ℕ) := cut b (fun j => (-1:ℚ)^j * b.choose j * scale a b j)
def A (a b : ℕ) := cut a (B a b * G a).coeff

theorem B_zero (a b : ℕ) : (B a b).coeff 0 = 1 := by
  simp [B,cut_coeff,scale]

theorem A_degree (a b : ℕ) : (A a b).natDegree ≤ a := cut_degree _ _
theorem B_degree (a b : ℕ) : (B a b).natDegree ≤ b := cut_degree _ _

theorem series_coeff (P : ℚ[X]) (N k : ℕ) (hk : k ≤ N) :
    (P * G N).coeff k =
      ∑ j ∈ range (k+1), P.coeff j * c (k-j) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j l => P.coeff j * (G N).coeff l)]
  apply sum_congr rfl
  intro j hj
  rw [G,cut_coeff,if_pos (by omega : k-j ≤ N)]

theorem convolution (a b N k : ℕ) (lo : b ≤ k) (hi : k ≤ N) :
    (B a b * G N).coeff k = alt b (summand a b k) := by
  rw [series_coeff _ _ _ hi]
  have sub : range (b+1) ⊆ range (k+1) := range_mono (by omega)
  rw [← sum_subset sub (f := fun j => (B a b).coeff j * c (k-j)) (by
    intro j _ hj
    rw [mem_range] at hj
    dsimp only
    rw [coeff_eq_zero_of_natDegree_lt ((B_degree _ _).trans_lt (by omega)),zero_mul])]
  unfold alt
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [B, cut_coeff,if_pos (by omega),summand,mul_assoc]

theorem matched (a b N : ℕ) (hab : b ≤ a) (k : ℕ) (hk : k ≤ a+b) (hn : k ≤ N) :
    (A a b - B a b * G N).coeff k = 0 := by
  rw [coeff_sub]
  by_cases lo : k ≤ a
  · rw [A,cut_coeff,if_pos lo,series_coeff _ _ _ lo,series_coeff _ _ _ hn,sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt ((A_degree _ _).trans_lt (by omega)),
        convolution _ _ _ _ (by omega) hn,middle_zero _ _ _ hab (by omega) hk,sub_self]

theorem exact_order (a b N : ℕ) (hn : a+b+1 ≤ N) :
    (A a b - B a b * G N).coeff (a+b+1) ≠ 0 := by
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt ((A_degree _ _).trans_lt (by omega)),
      convolution _ _ _ _ (by omega) hn,zero_sub]
  exact neg_ne_zero.mpr (next_ne _ _)

/-- The determinant cannot vanish away from zero, even after extension
of scalars. No nonvanishing assumption on either denominator at x is made. -/
theorem adjacent {S : Type*} [CommRing S] [IsDomain S] (f : ℚ →+* S)
    (hf : Function.Injective f) (x y : S) (hx : x ≠ 0) (a b : ℕ) (hab : b ≤ a)
    (hi : (A (a+1) (b+1)).eval₂ f x = y*(B (a+1) (b+1)).eval₂ f x)
    (lo : (A a b).eval₂ f x = y*(B a b).eval₂ f x) : False := by
  let m := a+b+1
  apply incompatible (m := m) (G := G m) f hf x y hx _ _ _ _ _ _ hi lo
  · intro i hi'
    exact matched _ _ _ (by omega) i (by unfold m at hi'; omega) hi'
  · intro i hi'
    exact matched _ _ _ hab i (by unfold m at hi';omega) hi'.le
  · exact exact_order _ _ _ le_rfl
  · rw [B_zero]; decide
  · exact (Nat.add_le_add (A_degree _ _) (B_degree _ _)).trans (by unfold m;omega)
  · exact (Nat.add_le_add (A_degree _ _) (B_degree _ _)).trans (by unfold m;omega)

end
end FirstPrimes.PadeDet
#print axioms FirstPrimes.PadeDet.matched
#print axioms FirstPrimes.PadeDet.exact_order
#print axioms FirstPrimes.PadeDet.adjacent
