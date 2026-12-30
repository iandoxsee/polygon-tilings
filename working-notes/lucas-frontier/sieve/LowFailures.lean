import IndexReduction

/-! Explicit counterexamples for low indices with the same admissibility
and witness conventions as EightIndices. The second recurrence coefficient
is C = -Q. Every row is checked by the Lean kernel.
Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted. -/
namespace FirstPrimes.IndexReduction.LowFailures
open FirstPrimes.Lucas

theorem square_step {p : ℤ} (hp : Prime p) (k : ℕ) (x : ℤ)
    (h : p^(2*k+1) ∣ x^2) : p^(2*k+2) ∣ x^2 := by
  have dx : p ∣ x := hp.dvd_of_dvd_pow ((dvd_pow_self _ (by omega : 2*k+1 ≠ 0)).trans h)
  obtain ⟨v,rfl⟩ := dx
  rw [mul_pow] at h ⊢
  induction k generalizing v with
  | zero => exact dvd_mul_right _ _
  | succ k ih =>
    rw [show 2*(k+1)+1=2+(2*k+1) by omega,pow_add,
      Int.mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)] at h
    rw [show 2*(k+1)+2=2+(2*k+2) by omega,pow_add,
      Int.mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)]
    have dx := hp.dvd_of_dvd_pow ((dvd_pow_self _ (by omega : 2*k+1 ≠ 0)).trans h)
    obtain ⟨w,rfl⟩ := dx
    rw [mul_pow] at h ⊢
    exact ih _ h

theorem admissible {P C : ℤ} (cop : IsCoprime P C) (nz : C ≠ 0)
    (disc : P^2+4*C ≠ 0) (safe : (C ≠ 1 ∧ C ≠ -1) ∨ (0 < P ∧ 0 < P^2+4*C)) :
    Admissible P C := by
  refine ⟨cop,nz,disc,?_⟩
  intro i hi
  rcases safe with ⟨hp,hn⟩|⟨hp,hd⟩
  · have hc : IsCoprime (U P C i) C := by
      induction i with
      | zero => omega
      | succ i ih =>
        cases i with
        | zero => exact ⟨1,0,by simp [U]⟩
        | succ n =>
          rw [U.eq_3]
          exact (cop.mul_left (ih (by omega))).add_mul_left_left _
    intro bad
    rw [bad] at hc
    obtain ⟨x,y,h⟩ := hc
    have d : C ∣ 1 := ⟨y,by simpa [mul_comm] using h.symm⟩
    exact (Int.isUnit_iff.mp (isUnit_of_dvd_one d)).elim hp hn
  · exact (regular_positive (show Regular P C from ⟨hp,nz,cop,hd⟩) hi).1.ne'

def pair (P C : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0,1)
  | i+1 => let t := pair P C i; (t.2,P*t.2+C*t.1)

theorem eval (P C : ℤ) (n : ℕ) : pair P C n = (U P C n, U P C (n+1)) := by
  induction n with
  | zero => simp [pair,U]
  | succ i ih => rw [pair,ih,U.eq_3]

def before (P C : ℤ) (i : ℕ) := if i=0 then 1 else (pair P C i).1

def cert (P C x y : ℤ) (n i j k : ℕ) (m z : ℤ) := decide
  (x*P+y*C=1 ∧ C≠0 ∧ P^2+4*C≠0 ∧ ((C≠1 ∧ C ≠ -1) ∨ (0<P ∧ 0<P^2+4*C)) ∧
   i<n ∧ j<n ∧ k<n ∧ (pair P C n).1=m*z^2 ∧
   m ∣ ((P^2+4*C)*before P C i*before P C j*before P C k)^4)

theorem reject (P C x y : ℤ) (n i j k : ℕ) (m z : ℤ)
    (row : cert P C x y n i j k m z = true) :
    Admissible P C ∧ ¬ ∃ p, OddAt P C p n := by
  unfold cert at row
  obtain ⟨bez,nz,disc,safe,hi,hj,hk,value,old⟩ := of_decide_eq_true row
  refine ⟨admissible ⟨x,y,bez⟩ nz disc safe,?_⟩
  rw [eval] at value
  change U P C n = m*z^2 at value
  rintro ⟨p,⟨pr,off,_,first⟩,r,odd,not_more⟩
  have hp := Nat.prime_iff_prime_int.mp pr
  have prev (a : ℕ) (ha : a < n) : ¬ (p:ℤ) ∣ before P C a := by
    unfold before
    split
    · exact hp.not_dvd_one
    · rw [eval]
      exact first a (by omega) ha
  have no : ¬ (p:ℤ) ∣ m := fun d =>
    hp.not_dvd_mul (hp.not_dvd_mul (hp.not_dvd_mul off (prev i hi)) (prev j hj))
      (prev k hk) (hp.dvd_of_dvd_pow (d.trans old))
  rw [value] at odd not_more
  exact not_more (dvd_mul_of_dvd_right (square_step hp r z
    (hp.pow_dvd_of_dvd_mul_left _ no odd)) _)

theorem bad (P C x y : ℤ) (n i j k : ℕ) (m z : ℤ)
    (row : cert P C x y n i j k m z = true) : ¬Good n :=
  fun g => (reject _ _ _ _ _ _ _ _ _ _ row).2
    (g _ _ (reject _ _ _ _ _ _ _ _ _ _ row).1)

def failures : List ℕ := [1,2,3,4,5,6,7,8,9,10,12,13,14,16,18,30]

theorem failed (n : ℕ) (h : n ∈ failures) : ¬Good n := by
  simp only [failures,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bad 1 1 1 0 1 0 0 0 1 1 (by decide +kernel)
  · exact bad 1 1 1 0 2 0 0 0 1 1 (by decide +kernel)
  · exact bad 1 2 1 0 3 0 0 0 3 1 (by decide +kernel)
  · exact bad 2 (-3) 2 1 4 0 0 0 (-4) 1 (by decide +kernel)
  · exact bad 1 1 1 0 5 0 0 0 5 1 (by decide +kernel)
  · exact bad 1 1 1 0 6 0 0 3 8 1 (by decide +kernel)
  · exact bad 1 (-2) 1 0 7 0 0 0 7 1 (by decide +kernel)
  · exact bad 1 (-2) 1 0 8 0 0 4 (-3) 1 (by decide +kernel)
  · exact bad 4 107 27 (-1) 9 0 0 3 369 1007 (by decide +kernel)
  · exact bad 2 3 (-1) 1 10 0 0 5 122 11 (by decide +kernel)
  · exact bad 1 1 1 0 12 0 3 4 144 1 (by decide +kernel)
  · exact bad 1 (-2) 1 0 13 0 0 0 (-1) 1 (by decide +kernel)
  · exact bad 3 (-5) 2 1 14 0 2 7 (-213) 13 (by decide +kernel)
  · exact bad 1 (-5) 1 0 16 0 0 8 279 17 (by decide +kernel)
  · exact bad 1 (-2) 1 0 18 0 6 9 85 1 (by decide +kernel)
  · exact bad 1 (-2) 1 0 30 6 10 15 (-24475) 1 (by decide +kernel)

theorem pell30 : Admissible 2 1 ∧ ¬ ∃ p, OddAt 2 1 p 30 :=
  reject 2 1 0 1 30 6 10 15 111944350 31 (by decide +kernel)

theorem complex30 : Admissible 1 (-2) ∧ ¬ ∃ p, OddAt 1 (-2) p 30 :=
  reject 1 (-2) 1 0 30 6 10 15 (-24475) 1 (by decide +kernel)

/-- The Pell sequence acquires 31 at index 30 with exact valuation two. -/
theorem pell_new : PrimitiveAt 2 1 31 30 ∧ (31:ℤ)^2 ∣ U 2 1 30 ∧
    ¬ (31:ℤ)^3 ∣ U 2 1 30 := by
  have val : U (2:ℤ) 1 30 = 107578520350 := by
    rw [← show (pair 2 1 30).1 = U 2 1 30 by rw [eval]]
    decide +kernel
  have earlier : ∀ i ∈ List.range 30, 0 < i → ¬ (31:ℤ) ∣ (pair 2 1 i).1 := by decide +kernel
  refine ⟨⟨by decide,by decide,by rw [val];decide,?_⟩,by rw [val];decide,by rw [val];decide⟩
  intro i hi lt
  have h := earlier i (List.mem_range.mpr lt) hi
  rwa [eval] at h

theorem lower_bound {B : ℕ} (all : ∀ n, B < n → Good n) : 30 ≤ B := by
  by_contra! hb
  exact failed 30 (by decide) (all 30 hb)

#print axioms square_step
#print axioms admissible
#print axioms eval
#print axioms reject
#print axioms failed
#print axioms pell30
#print axioms complex30
#print axioms pell_new
#print axioms lower_bound
end FirstPrimes.IndexReduction.LowFailures
