import FirstPrimes.SquareClass
import Mathlib.Tactic.NormNum

/-! Strict primitive prime divisors of odd multiplicity in Fibonacci
numbers at all indices divisible by 9 with no primes outside 2 and 3.
Sampling at 3 or 6 leaves only quadratic factors to check. -/
namespace FirstPrimes.FibThree
open Lucas

def X (b : ℕ) : ℤ := V 1 1 (3^(b+1))

private theorem odd_step (b : ℕ) : Odd ((3 : ℕ)^(b+1)) :=
  (show Odd (3 : ℕ) by decide).pow

private theorem step (b : ℕ) : X (b+1) = X b * ((X b)^2+3) := by
  unfold X
  rw [pow_succ (3 : ℕ) (b+1), V_mul, (odd_step b).neg_pow, one_pow, neg_neg]
  simp [V]
  ring

theorem residues (b : ℕ) : 4 ≤ X b ∧ (X b : ZMod 2) = 0 ∧ (X b : ZMod 3) = 1 := by
  induction b with
  | zero =>
    rw [show X 0 = 4 by decide]
    decide
  | succ b ih =>
    obtain ⟨hp,h2,h3⟩ := ih
    rw [step]
    push_cast
    exact ⟨hp.trans (le_mul_of_one_le_right (by omega) (by nlinarith)),
      by rw [h2]; decide, by rw [h3]; decide⟩

private theorem gap {a l : ℤ} (pos : 0 ≤ l) (lo : l^2 < a) (hi : a < (l+1)^2)
    (twist : ∀ y : ℤ, 3*y^2 ≠ a) : ¬ SquareClass 3 a.natAbs := by
  rintro ⟨y,hy⟩
  have hv := Int.natAbs_of_nonneg ((sq_nonneg _).trans lo.le)
  rcases hy with e|e <;> rw [e] at hv <;> push_cast at hv
  · rcases le_or_gt (y : ℤ) l with h|h
    · nlinarith [mul_self_le_mul_self (Int.natCast_nonneg y) h]
    · nlinarith [mul_self_le_mul_self (show 0 ≤ l+1 by omega) (show l+1 ≤ y by omega)]
  · exact twist y hv


private theorem atThree (b : ℕ) : ∃ q, OddAt (X b) 1 q 3 := by
  let p := X b
  have h : 4 ≤ p := (residues b).1
  have twist (y : ℤ) : 3*y^2 ≠ p^2+1 := by
    intro bad
    have e := congrArg (fun t : ℤ => (t : ZMod 3)) bad
    push_cast at e
    exact (show ∀ y x : ZMod 3, 3*y^2 ≠ x^2+1 by decide) _ _ e
  have ns : ¬ SquareClass 3 (p^2+1).natAbs :=
    gap (l:=p) (by omega) (by nlinarith) (by nlinarith) twist
  obtain ⟨q,k,hq,h3,d,nd⟩ := int_outside Nat.prime_three ns
  refine ⟨q,odd_factor (B:=1) (by decide) hq ?_ d nd ?_ ?_⟩
  · simp [U,p]
    ring
  · intro bad
    have ha : (q : ℤ) ∣ p^2+1 := dvd_trans (dvd_pow_self _ (by omega)) d
    have hh : (q : ℤ) ∣ (3 : ℤ) := by
      rw [show (3 : ℤ) = (p^2+4*1)*1 - (p^2+1) by ring]
      exact dvd_sub bad ha
    have : q ∣ 3 := by exact_mod_cast hh
    exact ((Nat.dvd_prime Nat.prime_three).mp this).elim hq.ne_one h3
  · intro i hi hi' hd
    rw [show i = 1 by
      exact ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_right (by omega),U]

private theorem atSix {p c : ℤ} (lo : 4 ≤ p) (h2 : (p : ZMod 2) = 0)
    (hc : (c = 1 ∧ (p : ZMod 3) = 1) ∨ c = -1) : ∃ q, OddAt p c q 6 := by
  let A := p^2+3*c
  let B := p*(p^2+c)
  have sign : c = 1 ∨ c = -1 := hc.imp_left And.left
  have hA : (A : ZMod 2) ≠ 0 := by
    unfold A
    rcases sign with rfl|rfl <;> push_cast <;> rw [h2] <;> decide
  have twist (y : ℤ) : 3*y^2 ≠ A := by
    intro bad
    unfold A at bad
    rcases hc with ⟨rfl,h3⟩|rfl
    · have e := congrArg (fun t : ℤ => (t : ZMod 3)) bad
      push_cast at e
      rw [h3] at e
      exact (show ∀ z : ZMod 3, 3*z^2 ≠ 1^2+3*1 by decide) _ e
    · have e := congrArg (fun t : ℤ => (t : ZMod 9)) bad
      push_cast at e
      exact (show ∀ z x : ZMod 9, 3*z^2 ≠ x^2+3*(-1) by decide) _ _ e
  have ns : ¬ SquareClass 3 A.natAbs := by
    unfold A
    rcases sign with rfl|rfl
    · exact gap (l:=p) (by omega) (by nlinarith) (by nlinarith) twist
    · exact gap (l:=p-1) (by omega) (by nlinarith) (by nlinarith) twist
  obtain ⟨q,k,hq,ne,d,nd⟩ := int_outside Nat.prime_three ns
  refine ⟨q,odd_factor (B:=B) (by decide) hq ?_ d nd ?_ ?_⟩
  · simp [U,A,B]; ring
  · intro bad
    have div : (q : ℤ) ∣ A := dvd_trans (dvd_pow_self _ (by omega)) d
    have hh : (q : ℤ) ∣ (6 : ℤ) := by
      rw [show (6 : ℤ) = (-c*p^4-2*p^2+2*c)*A + (c*p)*((p^2+4*c)*B) by
            unfold A B
            rcases sign with rfl|rfl <;> ring]
      exact dvd_add (dvd_mul_of_dvd_right div _) (dvd_mul_of_dvd_right bad _)
    have dd : q ∣ 2*3 := by change q ∣ 6; exact_mod_cast hh
    rcases hq.dvd_mul.mp dd with e|e
    · have eq := ((Nat.dvd_prime Nat.prime_two).mp e).resolve_left hq.ne_one
      apply hA
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact eq ▸ div
    · exact ((Nat.dvd_prime Nat.prime_three).mp e).elim hq.ne_one ne
  · intro i hi hi' hd
    have test : ∀ j : Fin 6, 0 < j.val → j.val ∣ 6 → j.val ∣ 2 ∨ j.val ∣ 3 := by decide
    rcases test ⟨i,hi'⟩ hi hd with H|H
    · apply dvd_trans (U_dvd_of_index_dvd _ _ H)
      apply dvd_mul_of_dvd_left
      simp [U]
    · apply dvd_trans (U_dvd_of_index_dvd _ _ H)
      apply dvd_mul_of_dvd_right
      apply dvd_of_eq
      simp [U]
      ring

private def Y (a b : ℕ) : ℤ := V 1 1 (2^a * 3^(b+1))

private theorem even_sign (a b : ℕ) : -(-(1 : ℤ))^(2^(a+1)*3^(b+1)) = -1 := by
  rw [pow_mul,pow_succ,Nat.mul_comm (2^a),pow_mul]
  norm_num

private theorem even_trace (a b : ℕ) :
    4 ≤ Y (a+1) b ∧ (Y (a+1) b : ZMod 2) = 0 := by
  induction a with
  | zero =>
    have step0 : Y 1 b = (X b)^2+2 := by
      unfold Y X
      rw [pow_one,Nat.mul_comm,V_mul,(odd_step b).neg_pow]
      simp [V]
      ring
    rw [step0]
    push_cast
    obtain ⟨hh,h2,_⟩ := residues b
    exact ⟨by nlinarith, by rw [h2]; decide⟩
  | succ a ih =>
    have e : Y (a+1+1) b = (Y (a+1) b)^2-2 := by
      unfold Y
      rw [show 2^(a+1+1)*3^(b+1) = (2^(a+1)*3^(b+1))*2 by ring, V_mul,even_sign]
      simp [V]
      ring
    rw [e]
    push_cast
    obtain ⟨hh,h2⟩ := ih
    refine ⟨by nlinarith,?_⟩
    rw [h2]; decide

/-- There is a strict primitive prime of odd multiplicity at every
Fibonacci index 2^a times 3^j with j at least two. -/
theorem powers (a b : ℕ) : ∃ q, OddAt 1 1 q (2^a * 3^(b+2)) := by
  cases a with
  | zero =>
    obtain ⟨q,hq⟩ := atThree b
    rw [pow_zero,one_mul,pow_succ (3 : ℕ) (b+1)]
    refine ⟨q,odd_transfer (pow_pos (by decide) _) (by decide)
      (supported_power (dvd_refl _) _) ?_⟩
    rw [(odd_step b).neg_pow,one_pow,neg_neg]
    exact hq
  | succ a =>
    have h : ∃ q, OddAt (Y a b) (-(-(1 : ℤ))^(2^a*3^(b+1))) q 6 := by
      cases a with
      | zero =>
        rw [pow_zero,one_mul,(odd_step b).neg_pow,one_pow,neg_neg]
        have e : Y 0 b = X b := by simp [Y,X]
        rw [e]
        exact atSix (residues b).1 (residues b).2.1 (Or.inl ⟨rfl,(residues b).2.2⟩)
      | succ a =>
        rw [even_sign]
        obtain ⟨lo,h2⟩ := even_trace a b
        exact atSix lo h2 (Or.inr rfl)
    obtain ⟨q,hq⟩ := h
    rw [show 2^(a+1)*3^(b+2) = (2^a*3^(b+1))*6 by ring]
    exact ⟨q,odd_transfer (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
      (by decide) ((supported_power (by decide) _).mul (supported_power (by decide) _)) hq⟩

end FirstPrimes.FibThree
