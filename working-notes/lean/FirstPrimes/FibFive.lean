import FirstPrimes.SquareClass
import Mathlib.Tactic.NormNum

/-! Strict primitive prime divisors of odd multiplicity in Fibonacci
numbers at every index divisible by 25 with no primes outside 2 and 5.
We sample at 5 or 10. The modulus 131 excludes the only residual twist. -/
namespace FirstPrimes.FibFive
open Lucas

def X (b : ℕ) : ℤ := V 1 1 (5^(b+1))

private theorem odd_step (b : ℕ) : Odd ((5 : ℕ)^(b+1)) :=
  (show Odd (5 : ℕ) by decide).pow

private theorem step (b : ℕ) : X (b+1) = X b * ((X b)^4+5*(X b)^2+5) := by
  unfold X
  rw [pow_succ (5 : ℕ) (b+1),V_five_step _ _ _ (odd_step b)]
  ring

theorem orbit (b : ℕ) : 11 ≤ X b ∧ (X b : ZMod 5) = 1 ∧
    ((X b : ZMod 131) = 11 ∨ (X b : ZMod 131) = 81 ∨
      (X b : ZMod 131) = 120 ∨ (X b : ZMod 131) = 50) := by
  induction b with
  | zero =>
    rw [show X 0 = 11 by decide]
    decide
  | succ b ih =>
    obtain ⟨hp,h5,h⟩ := ih
    rw [step]
    push_cast
    refine ⟨?_,by rw [h5]; decide,?_⟩
    · exact hp.trans (le_mul_of_one_le_right (by omega)
        (by nlinarith [sq_nonneg ((X b)^2),sq_nonneg (X b)]))
    rcases h with h|h|h|h <;> rw [h] <;> decide

set_option maxRecDepth 5000 in
private theorem no_twist (b : ℕ) (y : ℤ) :
    5*y^2 ≠ (X b)^4 + 3*(X b)^2 + 1 := by
  intro bad
  have e := congrArg (fun t : ℤ => (t : ZMod 131)) bad
  push_cast at e
  have f : ∀ z : ZMod 131, 5*z^2 ≠ 71 ∧ 5*z^2 ≠ 24 := by decide
  rcases (orbit b).2.2 with h|h|h|h <;> rw [h] at e
  · exact (f _).1 (e.trans (by decide))
  · exact (f _).2 (e.trans (by decide))
  · exact (f _).1 (e.trans (by decide))
  · exact (f _).2 (e.trans (by decide))

private theorem gap {a l : ℤ} (pos : 0 ≤ l) (lo : l^2 < a) (hi : a < (l+1)^2)
    (twist : ∀ y : ℤ, 5*y^2 ≠ a) : ¬ SquareClass 5 a.natAbs := by
  rintro ⟨y,hy⟩
  have hv := Int.natAbs_of_nonneg ((sq_nonneg _).trans lo.le)
  rcases hy with e|e <;> rw [e] at hv <;> push_cast at hv
  · rcases le_or_gt (y : ℤ) l with h|h
    · nlinarith [mul_self_le_mul_self (Int.natCast_nonneg y) h]
    · nlinarith [mul_self_le_mul_self (show 0 ≤ l+1 by omega) (show l+1 ≤ y by omega)]
  · exact twist y hv

private theorem atFive (b : ℕ) : ∃ q, OddAt (X b) 1 q 5 := by
  let p := X b
  have h : 11 ≤ p := (orbit b).1
  have ns : ¬ SquareClass 5 (p^4+3*p^2+1).natAbs :=
    gap (l:=p^2+1) (by nlinarith) (by nlinarith) (by nlinarith) (no_twist b)
  obtain ⟨q,k,hq,h5,d,nd⟩ := int_outside (by decide : Nat.Prime 5) ns
  refine ⟨q,odd_factor (B:=1) (by decide) hq ?_ d nd ?_ ?_⟩
  · rw [U_five]
    unfold p
    ring
  · intro bad
    have ha : (q : ℤ) ∣ p^4+3*p^2+1 := dvd_trans (dvd_pow_self _ (by omega)) d
    have hh : (q : ℤ) ∣ (5 : ℤ) := by
      rw [show (5 : ℤ) = p^4+3*p^2+1 - (p^2-1)*((p^2+4*1)*1) by ring]
      exact dvd_sub ha (dvd_mul_of_dvd_right bad _)
    have : q ∣ 5 := by exact_mod_cast hh
    exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp this).elim hq.ne_one h5
  · intro i hi hi' hd
    rw [show i = 1 by
      exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd).resolve_right (by omega),U]

private theorem atTen {p c : ℤ} (lo : 11 ≤ p) (h5 : (p : ZMod 5) ≠ 0)
    (hc : c = 1 ∨ c = -1) : ∃ q, OddAt p c q 10 := by
  let A := p^4+5*c*p^2+5
  let B := p*(p^4+3*c*p^2+1)
  have hA : (A : ZMod 5) ≠ 0 := by
    unfold A
    push_cast
    rw [show (5 : ZMod 5) = 0 by decide,zero_mul,zero_mul,add_zero,add_zero]
    exact (show ∀ z : ZMod 5, z ≠ 0 → z^4 ≠ 0 by decide) _ h5
  have h2 : (A : ZMod 2) ≠ 0 := by
    unfold A
    push_cast
    rcases hc with rfl|rfl <;> push_cast <;>
      exact (show ∀ z : ZMod 2, z^4+5*z^2+5 ≠ 0 by decide) _
  have twist (y : ℤ) : 5*y^2 ≠ A := by
    intro bad
    apply hA
    rw [← bad]
    push_cast
    rw [show (5 : ZMod 5) = 0 by decide,zero_mul]
  have ns : ¬ SquareClass 5 A.natAbs := by
    unfold A
    rcases hc with rfl|rfl
    · exact gap (l:=p^2+2) (by nlinarith) (by nlinarith) (by nlinarith) twist
    · exact gap (l:=p^2-3) (by nlinarith) (by nlinarith) (by nlinarith) twist
  obtain ⟨q,k,hq,ne,d,nd⟩ := int_outside (by decide : Nat.Prime 5) ns
  refine ⟨q,odd_factor (B:=B) (by decide) hq ?_ d nd ?_ ?_⟩
  · rw [show 10 = 5*2 by rfl,U_mul,U_five,V_five]
    rcases hc with rfl|rfl <;> simp [U,A,B] <;> ring
  · intro bad
    have div : (q : ℤ) ∣ A := dvd_trans (dvd_pow_self _ (by omega)) d
    have hh : (q : ℤ) ∣ (10 : ℤ) := by
      rw [show (10 : ℤ) = (-2*c*p^6-9*p^4-6*c*p^2+2)*A +
          (2*c*p^3+5*p)*((p^2+4*c)*B) by
            unfold A B
            rcases hc with rfl|rfl <;> ring]
      exact dvd_add (dvd_mul_of_dvd_right div _) (dvd_mul_of_dvd_right bad _)
    have dd : q ∣ 2*5 := by change q ∣ 10; exact_mod_cast hh
    rcases hq.dvd_mul.mp dd with e|e
    · have eq := ((Nat.dvd_prime Nat.prime_two).mp e).resolve_left hq.ne_one
      apply h2
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact eq ▸ div
    · exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp e).elim hq.ne_one ne
  · intro i hi hi' hd
    have test : ∀ j : Fin 10, 0 < j.val → j.val ∣ 10 → j.val ∣ 2 ∨ j.val ∣ 5 := by decide
    rcases test ⟨i,hi'⟩ hi hd with H|H
    · apply dvd_trans (U_dvd_of_index_dvd _ _ H)
      apply dvd_mul_of_dvd_left
      simp [U]
    · apply dvd_trans (U_dvd_of_index_dvd _ _ H)
      apply dvd_mul_of_dvd_right
      rw [U_five]
      apply dvd_of_eq
      rcases hc with rfl|rfl <;> ring

private def Y (a b : ℕ) : ℤ := V 1 1 (2^a * 5^(b+1))

private theorem even_sign (a b : ℕ) : -(-(1 : ℤ))^(2^(a+1)*5^(b+1)) = -1 := by
  rw [pow_mul,pow_succ,Nat.mul_comm (2^a),pow_mul]
  norm_num

private theorem even_trace (a b : ℕ) :
    11 ≤ Y (a+1) b ∧ ((Y (a+1) b : ZMod 5) = 3 ∨ (Y (a+1) b : ZMod 5) = 2) := by
  induction a with
  | zero =>
    have step0 : Y 1 b = (X b)^2+2 := by
      unfold Y X
      rw [pow_one,Nat.mul_comm,V_mul,(odd_step b).neg_pow]
      simp [V]
      ring
    rw [step0]
    push_cast
    obtain ⟨hh,h5,_⟩ := orbit b
    exact ⟨by nlinarith, by rw [h5]; decide⟩
  | succ a ih =>
    have e : Y (a+1+1) b = (Y (a+1) b)^2-2 := by
      unfold Y
      rw [show 2^(a+1+1)*5^(b+1) = (2^(a+1)*5^(b+1))*2 by ring, V_mul,even_sign]
      simp [V]
      ring
    rw [e]
    push_cast
    obtain ⟨hh,h5⟩ := ih
    refine ⟨by nlinarith,?_⟩
    rcases h5 with h|h <;> rw [h] <;> decide

/-- There is a strict primitive prime of odd multiplicity at every
Fibonacci index 2^a times 5^j with j at least two. -/
theorem powers (a b : ℕ) : ∃ q, OddAt 1 1 q (2^a * 5^(b+2)) := by
  cases a with
  | zero =>
    obtain ⟨q,hq⟩ := atFive b
    rw [pow_zero,one_mul,pow_succ (5 : ℕ) (b+1)]
    refine ⟨q,odd_transfer (pow_pos (by decide) _) (by decide)
      (supported_power (dvd_refl _) _) ?_⟩
    rw [(odd_step b).neg_pow,one_pow,neg_neg]
    exact hq
  | succ a =>
    have h : ∃ q, OddAt (Y a b) (-(-(1 : ℤ))^(2^a*5^(b+1))) q 10 := by
      cases a with
      | zero =>
        rw [pow_zero,one_mul,(odd_step b).neg_pow,one_pow,neg_neg]
        have e : Y 0 b = X b := by simp [Y,X]
        rw [e]
        exact atTen (orbit b).1 (by rw [(orbit b).2.1]; decide) (Or.inl rfl)
      | succ a =>
        rw [even_sign]
        obtain ⟨lo,h5⟩ := even_trace a b
        exact atTen lo (by rcases h5 with h|h <;> rw [h] <;> decide) (Or.inr rfl)
    obtain ⟨q,hq⟩ := h
    rw [show 2^(a+1)*5^(b+2) = (2^a*5^(b+1))*10 by ring]
    exact ⟨q,odd_transfer (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
      (by decide) ((supported_power (by decide) _).mul (supported_power (by decide) _)) hq⟩

end FirstPrimes.FibFive
