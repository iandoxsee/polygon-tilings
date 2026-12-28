import FirstPrimes.TargetFactors

namespace FirstPrimes.TargetEquivalence
open FirstPrimes.Lucas FirstPrimes.LucasTarget Finset

/-- Independent minus-sign recurrence, using Q rather than C. -/
def W (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => P * W P Q (n+1) - Q * W P Q n

/-- No positive-P hypothesis. No use of OddAt, prime witnesses, factorization,
signs, or cyclotomic factors. The quantifier over y states nonsquareness. -/
def MinusTarget : Prop :=
  ∀ P Q : ℤ, P.gcd Q = 1 → Odd P → Odd Q → P^2 > 4*Q →
  ∀ n : ℕ, n > 12 →
    let x := (W P Q n).natAbs
    let b := (P^2-4*Q).natAbs * ∏ j ∈ Icc 1 (n-1), (W P Q j).natAbs
    ∀ y : ℕ, x / x.gcd (b^x) ≠ y*y

theorem minus (P Q : ℤ) (n : ℕ) : W P Q n = U P (-Q) n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more i h g =>
    rw [W.eq_3,U.eq_3,h,g]
    ring

theorem reflect (P C : ℤ) (n : ℕ) :
    U (-P) C n = (-1:ℤ)^(n+1) * U P C n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more i h g =>
    rw [U.eq_3,U.eq_3,h,g,pow_succ _ (i+2),pow_succ _ (i+1)]
    ring

theorem reflect_abs (P C : ℤ) (n : ℕ) : (U (-P) C n).natAbs = (U P C n).natAbs := by
  simp [reflect,Int.natAbs_mul]

theorem reflect_test (P C : ℤ) (n : ℕ) (s : Finset ℕ) :
    Test (-P) C n s ↔ Test P C n s := by
  simp only [Test,mask,neg_sq,reflect_abs]

theorem translate (P Q : ℤ) (n : ℕ) :
    Test P (-Q) n (Ico 1 n) ↔
    (let x := (W P Q n).natAbs
     let b := (P^2-4*Q).natAbs * ∏ j ∈ Icc 1 (n-1), (W P Q j).natAbs
     ∀ y : ℕ, x / x.gcd (b^x) ≠ y*y) := by
  have e : Icc 1 (n-1) = Ico 1 n := by ext i;simp;omega
  simp only [Test,mask,remove,minus,e,mul_neg,← sub_eq_add_neg,IsSquare,not_exists]

theorem equivalent : Target ↔ MinusTarget := by
  constructor
  · intro ht P Q cop op oq disc n hn
    apply (translate P Q n).mp
    have hc := (Int.isCoprime_iff_gcd_eq_one.mpr cop).neg_right
    have hd : 0 < P^2 + 4*(-Q) := by omega
    rcases lt_trichotomy P 0 with h|h|h
    · rw [← reflect_test]
      have a : Admissible (-P) (-Q) := ⟨neg_pos.mpr h,hc.neg_left,op.neg,oq.neg,by rw [neg_sq];exact hd⟩
      exact (test_iff a (by omega)).mp (ht _ _ a n hn)
    · obtain ⟨k,hk⟩ := op;omega
    · have a : Admissible P (-Q) := ⟨h,hc,op,oq.neg,hd⟩
      exact (test_iff a (by omega)).mp (ht _ _ a n hn)
  · intro ht P C a n hn
    apply (test_iff a (by omega)).mpr
    have r := (translate P (-C) n).mpr (ht P (-C)
      (Int.isCoprime_iff_gcd_eq_one.mp a.cop.neg_right) a.oddP a.oddC.neg
      (by have := a.disc;omega) n hn)
    rwa [neg_neg] at r

theorem maximal : Target ↔ ∀ P C : ℤ, Admissible P C → ∀ n : ℕ, 13 ≤ n →
    Test P C n (LucasTarget.maximal n) := by
  exact ⟨fun t P C a n hn => (maximal_iff a (by omega)).mp (t P C a n hn),
    fun t P C a n hn => (maximal_iff a (by omega)).mpr (t P C a n hn)⟩

theorem fib_params : Admissible 1 1 := ⟨by decide, isCoprime_one_left,by decide,by decide,by decide⟩

theorem negative_params : Admissible 3 (-1) :=
  ⟨by decide,isCoprime_one_right.neg_right,by decide,by decide,by decide⟩

theorem fib_classification (t : Target) (s : Finset ℕ) (h : ∀ i ∈ s, 0 < i) :
    IsSquare (∏ i ∈ s, Nat.fib i) ↔ s ⊆ {1,2,3,6,12} ∧ (3 ∈ s ↔ 6 ∈ s) :=
  FibProducts.square_iff (t 1 1 fib_params) s h

end FirstPrimes.TargetEquivalence
