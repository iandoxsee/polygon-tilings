import PadeIntegers
import PadeSquare

/-! Uniform degree, denominator and absolute-size bounds on the two finite
error quotients used in place of local infinite series. -/
namespace FirstPrimes.PadeDet
open Polynomial Finset
noncomputable section

def Controlled (P : ℚ[X]) (n : ℕ) (H : ℚ) : Prop :=
  P.natDegree ≤ n ∧ ∀ i, Whole (4^n * P.coeff i) ∧ |P.coeff i| ≤ H

namespace Controlled
variable {P Q : ℚ[X]} {n m : ℕ} {U V : ℚ}

theorem nonneg (h : Controlled P n U) : 0 ≤ U :=
  (abs_nonneg _).trans (h.2 0).2

theorem enlarge (h : Controlled P n U) (hm : n ≤ m) : Controlled P m U := by
  refine ⟨h.1.trans hm,fun j => ⟨?_,(h.2 j).2⟩⟩
  rw [show (4:ℚ)^m = (4:ℚ)^(m-n) * 4^n by rw [← pow_add,Nat.sub_add_cancel hm],mul_assoc]
  exact (show Whole ((4:ℚ)^(m-n)) by simpa using Whole.nat (4^(m-n))).mul (h.2 j).1

theorem sub (h : Controlled P n U) (g : Controlled Q n V) :
    Controlled (P-Q) n (U+V) := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le h.1 g.1),?_⟩
  intro i
  rw [coeff_sub,mul_sub]
  obtain ⟨z,hz⟩ := (h.2 i).1
  obtain ⟨w,hw⟩ := (g.2 i).1
  exact ⟨⟨z-w,by rw [Int.cast_sub,hz,hw]⟩,
    (abs_sub _ _).trans (add_le_add (h.2 i).2 (g.2 i).2)⟩

theorem mul (h : Controlled P n U) (g : Controlled Q m V) :
    Controlled (P*Q) (n+m) ((((n+m:ℕ):ℚ)+1)*(U*V)) := by
  have deg := (natDegree_mul_le (p:=P) (q:=Q)).trans (Nat.add_le_add h.1 g.1)
  refine ⟨deg,?_⟩
  intro i
  have pos := mul_nonneg h.nonneg g.nonneg
  by_cases hi : n+m < i
  · rw [coeff_eq_zero_of_natDegree_lt (deg.trans_lt hi),mul_zero,abs_zero]
    exact ⟨⟨0,by simp⟩,mul_nonneg (by positivity) pos⟩
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j l => P.coeff j * Q.coeff l)]
  constructor
  · rw [mul_sum]
    apply Whole.sum
    intro j _
    rw [pow_add,mul_mul_mul_comm]
    exact (h.2 j).1.mul (g.2 (i-j)).1
  · apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_card_nsmul _ _ (U*V) ?_).trans
    · rw [card_range,nsmul_eq_mul,Nat.cast_succ]
      exact mul_le_mul_of_nonneg_right
        (add_le_add_right (Nat.cast_le.mpr (le_of_not_gt hi)) _) pos
    · intro j _
      dsimp only
      rw [abs_mul]
      exact mul_le_mul (h.2 j).2 (g.2 _).2 (abs_nonneg _) h.nonneg

theorem strip (h : Controlled P n U) (t : ℕ) (hd : X^t ∣ P) :
    ∃ T, P = X^t*T ∧ Controlled T n U := by
  obtain ⟨T,rfl⟩ := hd
  refine ⟨T,rfl,?_,?_⟩
  · by_cases hz : T=0
    · simp [hz]
    have deg := h.1
    rw [natDegree_mul (pow_ne_zero t X_ne_zero) hz,natDegree_X_pow] at deg
    omega
  · intro i
    simpa only [coeff_X_pow_mul] using h.2 (i+t)
end Controlled

theorem G_control (N : ℕ) : Controlled (G N) N 1 := by
  refine ⟨cut_degree _ _,?_⟩
  intro i
  rw [G,cut_coeff]
  split
  · rename_i hi
    exact ⟨c_int _ _ hi,c_bound _⟩
  · exact ⟨⟨0,by simp⟩,by simp⟩

theorem geometric_control (N : ℕ) : Controlled (geometric N) N 1 := by
  have he (i : ℕ) : (geometric N).coeff i = if i ≤ N then 1 else 0 := by
    simp [geometric,finset_sum_coeff,coeff_X_pow,Nat.lt_succ_iff]
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by rw [he,if_neg (by omega)]),?_⟩
  intro i
  rw [he]
  split
  · exact ⟨by simpa using Whole.nat (4^N), by simp⟩
  · exact ⟨⟨0,by simp⟩,by simp⟩

def height (a b : ℕ) : ℚ := 4^(a+b) * (a+b).factorial

theorem cast_control (P : ℤ[X]) (N a b : ℕ) (deg : P.natDegree ≤ N)
    (bounds : ∀ i, |P.coeff i| ≤ (4:ℤ)^(a+b)*(a+b).factorial) :
    Controlled (castPoly P) N (height a b) := by
  refine ⟨natDegree_map_le.trans deg,?_⟩
  intro i
  rw [castPoly,coeff_map,Int.coe_castRingHom]
  constructor
  · exact ⟨4^N * P.coeff i,by push_cast; rfl⟩
  · unfold height
    dsimp only
    exact_mod_cast bounds i

def spanBound (N : ℕ) : ℚ := 2*N+2

/-- Error of the finite square root, independent of both Padé degrees. -/
theorem sqrt_tail (N : ℕ) :
    ∃ T, (G N)^2 - geometric N = X^(N+1)*T ∧ Controlled T (2*N) (spanBound N) := by
  apply Controlled.strip _ _ (square_remainder N)
  have h := ((G_control N).mul (G_control N)).sub
    ((geometric_control N).enlarge (show N ≤ N+N by omega))
  rw [← pow_two,← two_mul] at h
  simpa only [spanBound,Nat.cast_mul,Nat.cast_ofNat,mul_one,add_assoc,one_add_one_eq_two] using h

theorem residual_tail (a b N t : ℕ) (hab : b ≤ a) (ha : a ≤ N)
    (ht : t ≤ a+b+1) (hN : t ≤ N+1) :
    ∃ T, residual a b N = X^t*T ∧ Controlled T (2*N) (spanBound N * height a b) := by
  have hd : X^t ∣ residual a b N := by
    rw [residual,cast_ZA,cast_ZB,mul_assoc,← mul_sub]
    exact dvd_mul_of_dvd_right (error_order _ _ _ _ hab ht hN) _
  apply Controlled.strip _ _ hd
  have hA := cast_control (ZA a b) (N+N) a b ((integer_degree _ _).1.trans (by omega))
    (fun i => (integer_height _ _ hab i).1)
  have hB := cast_control (ZB a b) N a b ((integer_degree _ _).2.trans (by omega))
    (fun i => (integer_height _ _ hab i).2)
  have h := hA.sub (hB.mul (G_control N))
  rw [← two_mul,Nat.cast_mul,Nat.cast_ofNat] at h
  unfold residual spanBound
  convert h using 1
  ring

end
end FirstPrimes.PadeDet
#print axioms FirstPrimes.PadeDet.sqrt_tail
#print axioms FirstPrimes.PadeDet.residual_tail
