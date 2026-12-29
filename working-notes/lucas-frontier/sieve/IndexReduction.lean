import FirstPrimes.FibSampling

/-! A reduction for both discriminant signs. As in Transfer, C = -Q.
The conclusion is a logical equivalence. No witness at any particular
index is assumed by the equivalence or proved unconditionally here. -/
namespace FirstPrimes.IndexReduction
open FirstPrimes.Lucas

structure Admissible (P C : ℤ) : Prop where
  cop : IsCoprime P C
  coeff : C ≠ 0
  disc : P^2 + 4*C ≠ 0
  nonzero : ∀ i : ℕ, 0 < i → U P C i ≠ 0

theorem sample {P C : ℤ} {r : ℕ} (h : Admissible P C) (hr : 0 < r) :
    Admissible (V P C r) (-(-C)^r) := by
  refine ⟨sampled_coprime h.cop hr, neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr h.coeff)), ?_, ?_⟩
  · rw [sampled_discriminant]
    exact mul_ne_zero h.disc (pow_ne_zero _ (h.nonzero r hr))
  · intro i hi he
    apply h.nonzero (r*i) (Nat.mul_pos hr hi)
    rw [U_mul, he, mul_zero]

def Good (n : ℕ) := ∀ P C : ℤ, Admissible P C → ∃ l, OddAt P C l n

def NoRepeat (n : ℕ) := ∀ p : ℕ, p.Prime → ¬ p*p ∣ n

def Boundary (B n : ℕ) := B < n ∧ ∀ p : ℕ, p.Prime → p*p ∣ n → n ≤ B*p

theorem boundary_iff (B : ℕ) :
    (∀ n, B < n → Good n) ↔ (∀ n, Boundary B n → Good n) := by
  refine ⟨fun h n hn => h n hn.1, ?_⟩
  intro base n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : ∀ p : ℕ, p.Prime → p*p ∣ n → n ≤ B*p
    · exact base n ⟨hn,h⟩
    push_neg at h
    obtain ⟨p, hp, ⟨m,hm⟩, hlarge⟩ := h
    rw [mul_assoc] at hm
    rw [hm, mul_comm B] at hlarge
    have big := lt_of_mul_lt_mul_left' hlarge
    have pos : 0 < p*m := Nat.zero_lt_of_lt big
    have small : p*m < n := hm.symm ▸ lt_mul_of_one_lt_left pos hp.one_lt
    intro P C a
    obtain ⟨l,hl⟩ := ih _ small big _ _ (sample a hp.pos)
    rw [hm]
    refine ⟨l,odd_transfer hp.pos pos ?_ hl⟩
    intro q hq hd
    exact dvd_mul_of_dvd_left hd _

def extra : List ℕ :=
  [32,36,40,44,45,48,49,50,52,54,56,60,63,75,81,90,98,121,125,147,
   150,169,242,289,338,361,529,841]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem table30 :
    ∀ p ∈ List.range 31, p.Prime → ∀ s ∈ List.range 31, p ∣ s → 30 < p*s →
    (4 ∣ p*s → p*s ≤ 60) → (9 ∣ p*s → p*s ≤ 90) → p*s ∈ extra := by
  decide

theorem sharp_iff :
    (∀ n, 30 < n → Good n) ↔
    (∀ n, 30 < n → NoRepeat n → Good n) ∧ (∀ n ∈ extra, Good n) := by
  constructor
  · intro h
    have above : ∀ n ∈ extra, 30 < n := by decide
    exact ⟨fun n hn _ => h n hn, fun n mem => h n (above n mem)⟩
  rintro ⟨sf,rest⟩
  apply (boundary_iff 30).mpr
  rintro n ⟨hn,minimal⟩
  by_cases h : NoRepeat n
  · exact sf n hn h
  unfold NoRepeat at h
  push_neg at h
  obtain ⟨p,hp,hdiv⟩ := h
  have bd := minimal p hp hdiv
  obtain ⟨m,hm⟩ := hdiv
  rw [mul_assoc] at hm
  subst n
  have hs : p*m ≤ 30 := by
    rw [mul_comm 30] at bd
    exact Nat.le_of_mul_le_mul_left bd hp.pos
  have hps : 0 < p*m := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hn; omega)
  have small := Nat.le_of_dvd hps (dvd_mul_right p m)
  apply rest
  exact table30 p (List.mem_range.mpr (by omega)) hp _ (List.mem_range.mpr (by omega))
    (dvd_mul_right p m) hn (minimal 2 Nat.prime_two) (minimal 3 Nat.prime_three)

#print axioms sharp_iff
end FirstPrimes.IndexReduction
