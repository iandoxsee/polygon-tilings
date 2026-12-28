import FirstPrimes.FibMixed
import FirstPrimes.FibThree
import FirstPrimes.FibFive
import FirstPrimes.FibProducts
import FirstPrimes.FibSampling

/-! The strict, odd-multiplicity Fibonacci theorem for all 5-smooth
indices. The unrestricted theorem remains open in this formalization. -/

namespace FirstPrimes.FibSmooth
open Finset Lucas FibProducts

def Smooth (n : ℕ) := ∃ a b c : ℕ, n = 2^a*3^b*5^c

theorem index_three : OddAt 1 1 2 3 := by
  refine ⟨⟨by decide,by decide,by decide,?_⟩,0,by decide,by decide⟩
  intro i hi lt
  exact (show ∀ j : Fin 3, 0 < j.val → ¬ ((2:ℕ):ℤ) ∣ U 1 1 j.val by decide)
    ⟨i,lt⟩ hi

theorem index_ten : OddAt 1 1 11 10 := by
  refine ⟨⟨by decide,by decide,by decide,?_⟩,0,by decide,by decide⟩
  intro i hi lt
  exact (show ∀ j : Fin 10, 0 < j.val → ¬ ((11:ℕ):ℤ) ∣ U 1 1 j.val by decide)
    ⟨i,lt⟩ hi

theorem witness (a b c : ℕ) (big : 2 < 2^a*3^b*5^c)
    (e5 : 2^a*3^b*5^c ≠ 5) (e6 : 2^a*3^b*5^c ≠ 6) (e12 : 2^a*3^b*5^c ≠ 12) :
    ∃ q, OddAt 1 1 q (2^a*3^b*5^c) := by
  match b,c with
  | 0,0 =>
    simp only [pow_zero,mul_one] at *
    match a with
    | 0 | 1 => contradiction
    | i+2 => exact FibSmall.powers i
  | 1,0 =>
    simp only [pow_zero,mul_one,pow_one] at *
    match a with
    | 0 => exact ⟨_,index_three⟩
    | 1 | 2 => contradiction
    | i+3 => exact FibSmall.triples i
  | i+2,0 =>
    rw [pow_zero,mul_one]
    exact FibThree.powers a i
  | 0,1 =>
    simp only [pow_zero,mul_one,pow_one] at *
    match a with
    | 0 => contradiction
    | 1 => exact ⟨_,index_ten⟩
    | i+2 => exact FibSmall.quintuples i
  | 0,i+2 =>
    rw [pow_zero,mul_one]
    exact FibFive.powers a i
  | i+1,j+1 => exact FibMixed.powers a i j

theorem exceptional {n q : ℕ} (h : OddAt 1 1 q n) :
    n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 12 := by
  obtain ⟨⟨hp,hd,hit,hfirst⟩,_⟩ := h
  have hq : q ∣ Nat.fib n := by rw [U_fib,Int.natCast_dvd_natCast] at hit; exact hit
  have test : ∀ p : Fin 145, p.val.Prime → p.val ∣ 144 → p.val = 2 ∨ p.val = 3 := by decide
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    apply hd
    rw [show Nat.fib 5 = 5 by decide] at hq
    norm_num
    exact_mod_cast hq
  · rintro rfl
    have d : q ∣ 8 := by simpa only [show Nat.fib 6 = 8 by decide] using hq
    have he := hp.dvd_of_dvd_pow (show q ∣ 2^3 by exact d)
    have eq := ((Nat.dvd_prime Nat.prime_two).mp he).resolve_left hp.ne_one
    subst q
    exact hfirst 3 (by decide) (by decide) (by decide)
  · rintro rfl
    have d : q ∣ 144 := by simpa only [show Nat.fib 12 = 144 by decide] using hq
    have le := Nat.le_of_dvd (by decide) d
    have r : q = 2 ∨ q = 3 := test ⟨q, by omega⟩ hp d
    rcases r with rfl|rfl
    · exact hfirst 3 (by decide) (by decide) (by decide)
    · exact hfirst 4 (by decide) (by decide) (by decide)

theorem classification (n : ℕ) (s : Smooth n) (big : 2 < n) :
    (∃ q, OddAt 1 1 q n) ↔ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 12 := by
  refine ⟨fun ⟨_,h⟩ => exceptional h, ?_⟩
  obtain ⟨a,b,c,rfl⟩ := s
  exact fun ⟨h5,h6,h12⟩ => witness a b c big h5 h6 h12

theorem tail {n : ℕ} (s : Smooth n) (hn : 13 ≤ n) : ∃ p : ℕ, OddAt 1 1 p n :=
  (classification n s (by omega)).mpr (by omega)

theorem fibonacci (n : ℕ) (sm : Smooth n) (hn : 13 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 5 ∧ (∀ i : ℕ, 0 < i → i < n → ¬ p ∣ Nat.fib i) ∧
      Odd ((Nat.fib n).factorization p) := by
  obtain ⟨p,⟨hp,hd,_,old⟩,k,h1,h2⟩ := tail sm hn
  simp only [U_fib, ← Nat.cast_pow, Int.natCast_dvd_natCast] at old h1 h2
  have hn0 := (Nat.fib_pos.mpr (show 0 < n by omega)).ne'
  rw [hp.pow_dvd_iff_le_factorization hn0] at h1 h2
  norm_num at hd
  exact ⟨p,hp,by exact_mod_cast hd,old,k,by omega⟩

theorem square_iff (s : Finset ℕ) (sm : ∀ i ∈ s, Smooth i) (pos : ∀ i ∈ s, 0 < i) :
    IsSquare (∏ i ∈ s, Nat.fib i) ↔ s ⊆ {1,2,3,6,12} ∧ (3 ∈ s ↔ 6 ∈ s) :=
  square_iff_on s pos (fun n h => tail (sm n h))

theorem sixteen (S : Finset ℕ) (sm : ∀ i ∈ S, Smooth i) (pos : ∀ i ∈ S, 0 < i)
    (base : ({1,2,3,6,12} : Finset ℕ) ⊆ S) :
    ({s ∈ S.powerset | IsSquare (∏ i ∈ s, Nat.fib i)}).card = 16 :=
  sixteen_on S pos base (fun n h => tail (sm n h))

theorem sample {r n : ℕ} (hr : 0 < r) (hn : 1 < n) (sm : Smooth (r*n)) (hi : 13 ≤ r*n) :
    ∃ p : ℕ, OddAt (V 1 1 r) (-(-(1 : ℤ))^r) p n := by
  obtain ⟨p,hp⟩ := tail sm hi
  exact ⟨p,odd_sample hr hn hp⟩

end FirstPrimes.FibSmooth
