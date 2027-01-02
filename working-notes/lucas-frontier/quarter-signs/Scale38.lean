import Cut38.PriceReview
import DoubleLog38

/- The public statement uses only the Lucas recurrence and elementary operations
   on integers. The proof uses the smaller three-system height construction. -/
noncomputable section
namespace Granville.Scale38
open Real LayerPrimitive DoubleLog38

/-- The exact power-of-two threshold, including both rounding steps. -/
theorem exactTail {P Q : ℤ} (hp : Admissible P Q) {n : ℕ}
    (hn : DoubleLog38.N ≤ n) : NewPrime P Q n :=
  PriceReview.sharpTail P Q hp n hn

-- Keep the exponents symbolic in the conversion, so the kernel never evaluates the tower.
private theorem decimalAsPowers (m n : ℕ) (h : 10 ^ (10 ^ m) ≤ n) :
    decimal m ≤ n := h

/-- A bound with no rounding or auxiliary parameters in its statement. -/
theorem uniform {P Q : ℤ} (hp : Admissible P Q) {n : ℕ}
    (hn : 10 ^ (10 ^ (5 * 10 ^ 1031)) ≤ n) : NewPrime P Q n :=
  exactTail hp (decimalBounds.2.trans (decimalAsPowers (5 * 10 ^ 1031) n hn))

theorem doubleExp {P Q : ℤ} (hp : Admissible P Q) {n : ℕ}
    (hn : exp (exp ((10:ℝ)^1032 + 77)) ≤ n) : NewPrime P Q n :=
  exactTail hp (roundBound hn)

/-- Expanded statement with all coefficient and prime conditions visible. -/
theorem recurrence (P Q : ℤ) (n : ℕ) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hc : IsCoprime P Q) (hd : P^2 - 4 * Q ≠ 0)
    (hnz : ∀ j : ℕ, 0 < j → U P Q j ≠ 0)
    (hn : 10 ^ (10 ^ (5 * 10 ^ 1031)) ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ ¬(p:ℤ) ∣ Q ∧ ¬(p:ℤ) ∣ P^2-4*Q ∧
    (∀ j, 0 < j → j < n → ¬(p:ℤ) ∣ U P Q j) ∧
    (p:ℤ) ∣ U P Q n ∧ ¬(p:ℤ)^2 ∣ U P Q n :=
  uniform ⟨hp,hq,hc,hd,hnz⟩ hn

/-- Lower bound on log log of the height parameter required by this interface. -/
theorem heightFloor (p : OAI.NumberTheory.Lucas.Setup) :
    (10:ℝ)^1032 < log (log p.H) := by
  have h : 1000 * (bits (10^10) 103:ℝ)^100 ≤ log p.H :=
    (PriceReview.unavoidable p).2.2
  have b : 0 < (bits (10^10) 103:ℝ) := by unfold bits; positivity
  apply lt_of_lt_of_le _ (log_le_log (by positivity) h)
  rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat]
  have l := (logBits (10^10) 103).1
  have c := mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 100)
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,
    show (100:ℝ) = 10^2 by norm_num,← pow_add] at c
  rw [show (10:ℝ)^2 = 100 by norm_num] at c
  exact lt_of_le_of_lt c (lt_add_of_pos_left _ (log_pos (by norm_num : (1:ℝ) < 1000)))

/-- A sufficient integer-exponent model for the comparisons used here.
    It is intentionally more restrictive than the underlying analytic inequalities.
    b,l,k are the exponents in beta, lambda and kappa respectively.
    g,t,m,h,d govern the scene width, its vertical scale, the mask, hub and digit bound. -/
def budget (b l k g t m h d : ℕ) : Prop :=
  b + 1 ≤ k ∧ m + k + 2 ≤ h ∧ h + 4 ≤ m + g ∧
  g + b + l + 1 ≤ t ∧ 2*t + g + 6 ≤ m ∧ h + 1 ≤ d

theorem budgetFloor {b l k g t m h d : ℕ} (hb : budget b l k g t m h d) :
    4*k + 2*b + 2*l + 29 ≤ d ∧ 6*b + 2*l + 33 ≤ d := by
  unfold budget at hb
  omega

theorem budgetMinimum : IsLeast {d : ℕ | ∃ g t m h, budget 10 5 11 g t m h d} 103 := by
  refine ⟨⟨17,33,89,102,by norm_num [budget]⟩, ?_⟩
  rintro d ⟨g,t,m,h,hb⟩
  exact (budgetFloor hb).1

#print axioms budgetMinimum
#print axioms recurrence
#print axioms doubleExp
#print axioms heightFloor
#print axioms PriceReview.oddTail
#print axioms PriceReview.setup_iff
#print axioms OAI.NumberTheory.ABC.Count.auxBound

end Granville.Scale38
