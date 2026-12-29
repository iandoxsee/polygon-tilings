import CyclotomicQuotient
import FirstPrimes.Recurrence

/-! Integral Lucas cyclotomic value and specialization at any pair of roots. -/
namespace FirstPrimes.CyclotomicChain
open Polynomial Finset FirstPrimes.Lucas

noncomputable def value (n : ℕ) (P Q : ℤ) :=
  let a := n.totient / 2
  let c := (cyclotomic n ℤ).coeff
  (∑ i ∈ range a, c i * Q^i * V P (-Q) (n.totient-2*i)) + c a * Q^a

variable {R : Type} [CommRing R] {x y : R} {P Q : ℤ} {n : ℕ}

theorem V_cast (hp : (P:R) = x+y) (hq : (Q:R) = x*y) (i : ℕ) :
    ((V P (-Q) i : ℤ) : R) = x^i + y^i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [V]; ring
  | one => simpa [V] using hp
  | more i hi hi' =>
    rw [V.eq_3, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_neg,
      hi, hi', hp, hq, pow_succ x i, pow_succ y i, pow_succ x (i+1), pow_succ y (i+1), pow_succ x i, pow_succ y i]
    ring

private theorem pairs (f : ℕ → R) (a : ℕ) :
    (∑ i ∈ range (2*a+1), f i) = (∑ i ∈ range a, (f i + f (2*a-i))) + f a := by
  rw [show 2*a+1 = (a+1)+a by omega, sum_range_add, sum_range_succ,
    ← sum_range_reflect (fun i => f (a+1+i)) a, sum_add_distrib, add_right_comm]
  have h : (∑ i ∈ range a, f (a+1+(a-1-i))) = ∑ i ∈ range a, f ((a+1+a)-i-1) := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    congr 1
    omega
  simp only [show ∀ i, a+1+a-i-1 = 2*a-i by intro i; omega] at h
  exact congrArg (fun b => (∑ i ∈ range a, f i) + b + f a) h

theorem specialize (hn : 2 < n) (hp : (P:R) = x+y) (hq : (Q:R) = x*y) :
    (value n P Q : R) = hom n x y := by
  obtain ⟨a,ha⟩ := Nat.totient_even hn
  rw [← two_mul] at ha
  have hc (i : ℕ) (hi : i ≤ 2*a) :
      (cyclotomic n ℤ).coeff (2*a-i) = (cyclotomic n ℤ).coeff i := by
    have h := coeff_reverse (cyclotomic n ℤ) i
    rw [rev_cyclo (by omega), natDegree_cyclotomic, ha, revAt_le hi] at h
    exact h.symm
  unfold value hom
  simp only [ha, Nat.mul_div_cancel_left _ (show 0 < 2 by decide), Int.cast_add,
    Int.cast_sum, Int.cast_mul, Int.cast_pow, hq, V_cast hp hq]
  rw [pairs, show 2*a-a = a by omega]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [hc i (by omega), show 2*a-(2*a-i) = i by omega, mul_pow]
    have he : 2*a-i = i + (2*a-2*i) := by omega
    rw [he, pow_add, pow_add]
    ring
  · rw [mul_pow, mul_assoc]

theorem mod_eight (hn : 2 < n) (hs : Squarefree n) (hp : Odd P) (hq : Q % 8 = 4) :
    value n P Q % 8 = 5 := by
  have hp4 : (P : ZMod 8) * 4 = 4 := by
    obtain ⟨k, rfl⟩ := hp
    push_cast
    exact (show ∀ z : ZMod 8, (2*z+1)*4 = 4 by decide) k
  have hp' : (P : ZMod 8) = 4 + ((P:ZMod 8)-4) := by ring
  have hq' : (Q : ZMod 8) = 4 * ((P:ZMod 8)-4) := by
    rw [← ZMod.intCast_mod Q 8, show Q % (8:ℕ) = 4 by exact hq]
    push_cast
    rw [mul_sub, mul_comm 4 (P:ZMod 8), hp4]
    decide
  have h := specialize hn hp' hq'
  rw [hom_four hp4 hn hs] at h
  have he := (ZMod.intCast_eq_intCast_iff' (value n P Q) 5 8).mp (by simpa using h)
  exact he


theorem value_quotient {F : Type} [Field F] {H q : ℕ}
    (hH : 2 < H) (hq : q.Prime) (hd : ¬ q ∣ H)
    {g b : F} (hg : g ≠ 0) (hP : (P:F) = g*b+b) (hQ : (Q:F) = g*b*b)
    (hn : eval g (cyclotomic H F) ≠ 0) (hp : g^(q-1) = 1 ∨ g^(q+1) = 1) :
    (value (H*q) P Q : F) = (Q:F)^((H*q).totient / 2) := by
  have h2 : 2 < H*q := lt_of_lt_of_le hH (Nat.le_mul_of_pos_right _ hq.pos)
  rw [specialize h2 hP hQ, quotient hH hq hd hg hn hp, hQ]

end FirstPrimes.CyclotomicChain
