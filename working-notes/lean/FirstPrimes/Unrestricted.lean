import FirstPrimes.LucasNorm
import FirstPrimes.TargetEquivalence

/-! Odd primitive divisors of Lucas numbers. The only assumptions in the
main result are the stated conditions on the parameters and index.
The arithmetic comparison follows from integral matrix reciprocity. -/
namespace FirstPrimes.Unrestricted
open FirstPrimes.LucasTarget FirstPrimes.Lucas FirstPrimes.LucasNorm
open FirstPrimes.UnitPoly FirstPrimes.LatticeBridge FirstPrimes.TracePlaces
open FirstPrimes.ExplicitComparison FirstPrimes.RankFactors FirstPrimes.RefNorm
open FirstPrimes.TraceUnits FirstPrimes.TargetEquivalence

theorem reciprocity : Reciprocity := by
  intro P C h a m hm o t e x u _ nx ou cu
  have p : 0 < (places m).card :=
    Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),Nat.coprime_one_right _,by omega⟩⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  let s : PowerBasis.Idx k ≃ ↥(places m) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hk])
  obtain ⟨T,g⟩ := TracePlaces.model hm o s
  have g' : PowerBasis.Model (θ s) T := g
  let both := decide (coeff C a % 4 = 3)
  let v := RefNorm.slope both
  have hb : B P C a ≡ -1 [ZMOD 4] := by
    have := TraceQuotient.residue h a
    unfold Int.ModEq;omega
  have hv : coeff C a ≡ v [ZMOD 4] := by
    have hc : Odd (coeff C a) := by
      unfold coeff;split
      · exact h.oddC
      · exact h.oddC.neg.pow
    rw [Int.odd_iff] at hc
    unfold v RefNorm.slope both Int.ModEq
    simp only [decide_eq_true_eq]
    split <;> omega
  have cv : IsCoprime v (PowerBasis.H T (-1) v).det := by
    unfold v RefNorm.slope
    split
    · exact isCoprime_one_left.neg_left
    · exact isCoprime_one_left
  have ev : -1+v*v ≡ 0 [ZMOD (PowerBasis.H T (-1) v).det] := by
    have vv : -1+v*v = 0 := by unfold v RefNorm.slope;split <;> decide
    rw [vv]
  obtain ⟨od,cop,rt⟩ := input h a hm o g' t e
  obtain ⟨r,q⟩ := GlobalQR.global g' _ _ (-1) v t v (poly m both x u)
    (fun i => positive h a m (s i)) (fun i => (ref_sign hm o (s i).property both).1)
    hb hv od cop cv rt ev (unit_poly hm o g' nx ou cu both)
  rw [RefNorm.jacobi hm o g' both q,mul_one,absolute h a hm o g',apply_int] at r
  rw [r,← recover hm o nx ou cu both,← sum_places s]
  apply congrArg sign
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg₂ (· * ·) (ref_sign hm o (s i).property both).2
    (apply_sign hm o (s i).property nx ou cu both)

/-- Unconditional conclusion with exactly the original target type. -/
theorem target : Target := ExplicitComparison.target reciprocity

theorem rank (P C : ℤ) (h : Admissible P C) (n : ℕ) (hn : 13 ≤ n) :
    ∃ p, RankForm P C p n := by
  obtain ⟨p,hp⟩ := target P C h n hn
  exact ⟨p,(rank_iff h (by omega)).mp hp⟩

theorem minus_target : MinusTarget := equivalent.mp target

theorem maximal_test (P C : ℤ) (h : Admissible P C) (n : ℕ) (hn : 13 ≤ n) :
    Test P C n (LucasTarget.maximal n) := TargetEquivalence.maximal.mp target P C h n hn

theorem fibonacci (s : Finset ℕ) (h : ∀ i ∈ s, 0 < i) :
    IsSquare (∏ i ∈ s, Nat.fib i) ↔ s ⊆ {1,2,3,6,12} ∧ (3 ∈ s ↔ 6 ∈ s) :=
  fib_classification target s h

/-- Standard minus-sign convention, with either sign of P. No quantifier
over auxiliary primes, comparison laws or index factorizations. -/
theorem primitive_odd (P Q : ℤ) (co : P.gcd Q = 1) (op : Odd P) (oq : Odd Q)
    (hd : 4*Q < P^2) (n : ℕ) (hn : 12 < n) :
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ (P^2-4*Q).natAbs ∧
      (∀ j : ℕ, p ∣ (W P Q j).natAbs ↔ n ∣ j) ∧
      Odd ((W P Q n).natAbs.factorization p) := by
  have ap : Admissible |P| (-Q) := by
    have c := (Int.isCoprime_iff_gcd_eq_one.mpr co).neg_right
    rcases le_or_gt 0 P with h|h
    · rw [abs_of_nonneg h]
      exact ⟨by have := Int.odd_iff.mp op;omega,c,op,oq.neg,by omega⟩
    · rw [abs_of_neg h]
      exact ⟨neg_pos.mpr h,c.neg_left,op.neg,oq.neg,by rw [neg_sq];omega⟩
  have e (j : ℕ) : (W P Q j).natAbs = (U |P| (-Q) j).natAbs := by
    rw [minus]
    rcases le_or_gt 0 P with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,reflect_abs]
  rw [show P^2-4*Q=|P|^2+4*(-Q) by rw [sq_abs];ring]
  simp only [e]
  exact rank _ _ ap n hn

end FirstPrimes.Unrestricted
