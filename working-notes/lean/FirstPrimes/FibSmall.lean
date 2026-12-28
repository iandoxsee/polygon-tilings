import FirstPrimes.SquareClass
import Mathlib.Tactic.NormNum

/-! Powers of two and their triples and quintuples in Fibonacci.
We use the strict primitive-divisor convention. -/
namespace FirstPrimes.FibSmall
open Lucas

def T (a : ℕ) : ℤ := V 1 1 (2^(a+1))

theorem sampleSign (a : ℕ) : -(-(1 : ℤ))^(2^(a+1)) = -1 := by
  rw [pow_succ, Nat.mul_comm, pow_mul]
  norm_num

theorem step (a : ℕ) : T (a+1) = T a ^ 2 - 2 := by
  unfold T
  rw [pow_succ (2 : ℕ) (a+1), V_mul, sampleSign]
  simp [V]
  ring

theorem residues (a : ℕ) : 3 ≤ T a ∧ (T a : ZMod 4) = 3 ∧
    ((T a : ZMod 5) = 3 ∨ (T a : ZMod 5) = 2) := by
  induction a with
  | zero =>
    rw [show T 0 = 3 by decide]
    decide
  | succ a ih =>
    obtain ⟨h,h4,h5⟩ := ih
    rw [step]
    push_cast
    refine ⟨by nlinarith,by rw [h4]; decide,?_⟩
    rcases h5 with h|h <;> rw [h] <;> decide

theorem not_three (a : ℕ) : (T (a+1) : ZMod 3) ≠ 0 := by
  rw [step]
  push_cast
  exact (show ∀ x : ZMod 3, x^2 - 2 ≠ 0 by decide) _

private theorem from_factor {P A B X Y : ℤ} {n b : ℕ}
    (pos : 0 < n) (hb : b.Prime)
    (fact : U P (-1) n = B*A)
    (old : ∀ i : ℕ, 0 < i → i < n → i ∣ n → U P (-1) i ∣ B)
    (bez : X*A + Y*((P^2+4*(-1))*B) = 2*b)
    (nob : ¬(b : ℤ) ∣ A)
    (ns : ¬ SquareClass 2 A.natAbs) :
    ∃ q, OddAt P (-1) q n := by
  obtain ⟨q,k,hq,h2,d,nd⟩ := int_outside Nat.prime_two ns
  have ha : (q : ℤ) ∣ A := dvd_trans (dvd_pow_self _ (by omega)) d
  refine ⟨q,odd_factor pos hq fact d nd ?_ old⟩
  intro h
  have hd : (q : ℤ) ∣ 2*b := by
    rw [← bez]
    exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right h _)
  have dd : q ∣ 2*b := by exact_mod_cast hd
  rcases hq.dvd_mul.mp dd with h|h
  · exact ((Nat.dvd_prime Nat.prime_two).mp h).elim hq.ne_one h2
  · have eq := ((Nat.dvd_prime hb).mp h).resolve_left hq.ne_one
    exact nob (eq ▸ ha)

private theorem square_mod4 (A : ℤ) (pos : 0 ≤ A) (h : (A : ZMod 4) = 3) :
    ¬ SquareClass 2 A.natAbs := by
  rintro ⟨y,hy⟩
  have hv := Int.natAbs_of_nonneg pos
  rcases hy with h'|h' <;> rw [h'] at hv <;> rw [← hv] at h <;> push_cast at h
  · exact (show ∀ z : ZMod 4, z^2 ≠ 3 by decide) _ h
  · exact (show ∀ z : ZMod 4, 2*z^2 ≠ 3 by decide) _ h

private theorem trace8 (a : ℕ) : (T a : ZMod 8) = 3 ∨ (T a : ZMod 8) = 7 := by
  cases a with
  | zero => rw [show T 0 = 3 by decide]; decide
  | succ i =>
    rw [step]
    push_cast
    have ha : (T i : ZMod 8) ^ 2 = 1 := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (T i - 3) 4).mp (by
        push_cast; rw [(residues i).2.1, sub_self])
      obtain ⟨b,hb⟩ := h
      have he : T i = 4*b+3 := by norm_num at hb; linarith
      rw [he]
      push_cast
      exact (show ∀ t : ZMod 8, (4*t+3)^2 = 1 by decide) _
    rw [ha]
    decide

private theorem trace2 (a : ℕ) : (T a : ZMod 2) = 1 := by
  induction a with
  | zero => rw [show T 0 = 3 by decide]; decide
  | succ i ih => rw [step]; push_cast; rw [ih]; decide

private theorem atTwo (a : ℕ) : ∃ q, OddAt (T a) (-1) q 2 := by
  obtain ⟨h,h4,_⟩ := residues a
  apply from_factor (A := T a) (B := 1) (X := T a) (Y := -1)
    (by decide) Nat.prime_two
  · simp [U]
  · intro i hi hi' _
    rw [show i = 1 by omega, U]
  · norm_num; ring
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,trace2]
    decide
  · exact square_mod4 _ (by omega) h4

private theorem atSix (a : ℕ) : ∃ q, OddAt (T (a+1)) (-1) q 6 := by
  let p := T (a+1)
  have h : 3 ≤ p := (residues _).1
  apply from_factor (A := p^2 - 3) (B := p*(p^2-1))
    (X := p^4-2*p^2-2) (Y := -p) (by decide) Nat.prime_three
  · simp [U,p]; ring
  · intro i hi hi' hd
    have test : ∀ j : Fin 6, 0 < j.val → j.val ∣ 6 → j.val ∣ 2 ∨ j.val ∣ 3 := by decide
    rcases test ⟨i,hi'⟩ hi hd with H|H
    · apply dvd_trans (U_dvd_of_index_dvd _ _ H)
      apply dvd_mul_of_dvd_left
      simp [U,p]
    · apply dvd_trans (U_dvd_of_index_dvd _ _ H)
      apply dvd_mul_of_dvd_right
      simp [U,p,sub_eq_add_neg]
      ring_nf
      simp
  · dsimp [p]; norm_num; ring
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact (show ∀ t : ZMod 3, t ≠ 0 → t^2 - 3 ≠ 0 by decide) _ (not_three a)
  · have hz : ((p^2 - 3 : ℤ) : ZMod 8) = 6 := by
      push_cast
      rcases trace8 (a+1) with e|e <;> unfold p <;> rw [e] <;> decide
    rintro ⟨y,hy⟩
    have hv := Int.natAbs_of_nonneg (show 0 ≤ p^2-3 by nlinarith)
    rcases hy with e|e <;> rw [e] at hv <;> rw [← hv] at hz <;> push_cast at hz
    · exact (show ∀ z : ZMod 8, z^2 ≠ 6 by decide) _ hz
    · exact (show ∀ z : ZMod 8, 2*z^2 ≠ 6 by decide) _ hz

private theorem atTen (a : ℕ) : ∃ q, OddAt (T a) (-1) q 10 := by
  let p := T a
  have h : 3 ≤ p := (residues _).1
  apply from_factor (A := p^4-5*p^2+5) (B := p*(p^4-3*p^2+1))
    (X := 2*p^6-9*p^4+6*p^2+2) (Y := -2*p^3+5*p) (by decide)
    (by decide : Nat.Prime 5)
  · rw [show 10 = 5*2 by rfl,U_mul,U_five,V_five]
    simp [U,p]
    ring
  · intro i hi hi' hd
    have test : ∀ j : Fin 10, 0 < j.val → j.val ∣ 10 → j.val ∣ 2 ∨ j.val ∣ 5 := by decide
    rcases test ⟨i,hi'⟩ hi hd with H|H
    · apply dvd_trans (U_dvd_of_index_dvd _ _ H)
      apply dvd_mul_of_dvd_left
      simp [U,p]
    · apply dvd_trans (U_dvd_of_index_dvd _ _ H)
      apply dvd_mul_of_dvd_right
      rw [U_five]
      apply dvd_of_eq
      unfold p
      ring
  · dsimp [p]; norm_num; ring
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rcases (residues a).2.2 with e|e <;> unfold p <;> rw [e] <;> decide
  · have low : (p^2-3)^2 < p^4-5*p^2+5 := by nlinarith
    have high : p^4-5*p^2+5 < (p^2-2)^2 := by nlinarith
    have hv := Int.natAbs_of_nonneg ((sq_nonneg _).trans low.le)
    rintro ⟨y,hy⟩
    rcases hy with e|e <;> rw [e] at hv <;> push_cast at hv
    · have hgap : (y : ℤ) ≤ p^2-3 ∨ p^2-2 ≤ (y : ℤ) := by omega
      rcases hgap with le|le
      · nlinarith [mul_self_le_mul_self (Int.natCast_nonneg y) le]
      · nlinarith [mul_self_le_mul_self (show 0 ≤ p^2-2 by nlinarith) le]
    · have hz := congrArg (fun z : ℤ => (z : ZMod 2)) hv
      dsimp [p] at hz
      push_cast at hz
      rw [trace2] at hz
      exact (show ∀ t : ZMod 2, 2*t^2 ≠ 1^4-5*1^2+5 by decide) _ hz

private theorem liftOdd {n a : ℕ} (pos : 0 < n) (even : 2 ∣ n)
    (h : ∃ q, OddAt (T a) (-1) q n) : ∃ q, OddAt 1 1 q (2^(a+1)*n) := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q,odd_transfer (pow_pos (by decide) _) pos (supported_power even _) ?_⟩
  rw [sampleSign]
  exact hq

theorem powers (a : ℕ) : ∃ q, OddAt 1 1 q (2^(a+2)) := by
  rw [pow_succ (2 : ℕ) (a+1)]
  exact liftOdd (by decide) (by decide) (atTwo a)

theorem triples (a : ℕ) : ∃ q, OddAt 1 1 q (2^(a+3)*3) := by
  rw [show 2^(a+3)*3 = 2^(a+1+1)*6 by ring]
  exact liftOdd (by decide) (by decide) (atSix a)

theorem quintuples (a : ℕ) : ∃ q, OddAt 1 1 q (2^(a+2)*5) := by
  rw [show 2^(a+2)*5 = 2^(a+1)*10 by ring]
  exact liftOdd (by decide) (by decide) (atTen a)

end FirstPrimes.FibSmall
