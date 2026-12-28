import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Coprime.Basic
import FirstPrimes.Recurrence
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic

/-! Transfer a primitive divisor with its exact multiplicity from a sampled
Lucas sequence back to the original sequence. No cyclotomic assumptions. -/

namespace FirstPrimes.Lucas

/-- The strict convention, excluding the discriminant. -/
def PrimitiveAt (P C : ℤ) (q n : ℕ) : Prop :=
  q.Prime ∧ ¬ (q : ℤ) ∣ P^2 + 4*C ∧ (q : ℤ) ∣ U P C n ∧
  ∀ i : ℕ, 0 < i → i < n → ¬ (q : ℤ) ∣ U P C i

def OddAt (P C : ℤ) (q n : ℕ) : Prop :=
  PrimitiveAt P C q n ∧ ∃ k : ℕ,
    (q : ℤ)^(2*k+1) ∣ U P C n ∧ ¬ (q : ℤ)^(2*k+2) ∣ U P C n

variable {R : Type} [CommRing R] (p c : R)

theorem trace_eq (n : ℕ) : V p c n = 2 * U p c (n+1) - p * U p c n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [V,U]
  | one => simp [V,U]; ring
  | more i hi hi' =>
    rw [V, hi', hi, U.eq_3 p c (i+1), U.eq_3 p c i]
    ring

theorem cassini (n : ℕ) :
    U p c (n+1)^2 - p * U p c n * U p c (n+1) - c * U p c n ^ 2 = (-c)^n := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    rw [pow_succ (-c), ← ih, U.eq_3 p c n]
    ring

theorem sampled_discriminant (m : ℕ) :
    V p c m ^ 2 + 4 * (-(-c)^m) = (p^2+4*c) * U p c m ^ 2 := by
  rw [trace_eq, ← cassini]
  ring

theorem U_shift (i j : ℕ) :
    U p c (i+j+1) = U p c (i+1)*U p c (j+1) + c*U p c i*U p c j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [U]
  | one => rw [U.eq_3 p c i]; simp [U]; ring
  | more j hj hj' =>
    rw [show i+(j+2)+1 = i+j+1+2 by omega, U.eq_3 p c (i+j+1),
        show (i+j+1).succ = i+(j+1)+1 by omega, hj', hj, U.eq_3 p c (j+1), U.eq_3 p c j]
    ring

variable {P C : ℤ} {q r n m L : ℕ}

theorem U_dvd_of_index_dvd (P C : ℤ) (h : r ∣ n) : U P C r ∣ U P C n := by
  obtain ⟨k, rfl⟩ := h
  rw [U_mul]
  exact dvd_mul_right _ _

/-- The first occurrence divides every occurrence. -/
theorem first_dvd (hq : q.Prime) (hc : ¬ (q : ℤ) ∣ C)
    (hr : 0 < r) (hd : (q : ℤ) ∣ U P C r)
    (hfirst : ∀ i : ℕ, 0 < i → i < r → ¬ (q : ℤ) ∣ U P C i)
    (hn : (q : ℤ) ∣ U P C n) : r ∣ n := by
  have prime := Nat.prime_iff_prime_int.mp hq
  have next : ¬ (q : ℤ) ∣ U P C (r+1) := by
    intro bad
    have hpow : (q : ℤ) ∣ (-C)^r := by
      rw [← cassini]
      exact dvd_sub (dvd_sub (dvd_pow bad (by decide)) (dvd_mul_of_dvd_right bad _))
        (dvd_mul_of_dvd_right (dvd_pow hd (by decide)) _)
    exact hc (dvd_neg.mp (prime.dvd_of_dvd_pow hpow))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ r
    · have : n = 0 ∨ n = r := by
        by_contra! hn'
        exact hfirst n (by omega) (by omega) hn
      rcases this with rfl|rfl
      · exact dvd_zero _
      · exact dvd_refl _
    obtain ⟨j,hj⟩ : ∃ j, n = r+j+1 := ⟨n-r-1, by omega⟩
    rw [hj, U_shift] at hn
    have hjd := (prime.dvd_or_dvd ((dvd_add_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd C) (U P C j))).mp hn)).resolve_left next
    rw [hj, Nat.add_assoc]
    exact dvd_add (dvd_refl _) (ih (j+1) (by omega) hjd)

/-- All primes of the multiplier already divide the base index. -/
def Supported (m L : ℕ) := ∀ b : ℕ, b.Prime → b ∣ m → b ∣ L

theorem missing_prime (hL : 0 < L) (hs : Supported m L)
    (h : r ∣ m*L) (hlt : r < m*L) :
    ∃ i, 0 < i ∧ i < L ∧ r ∣ m*i := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨b,hb,hd⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by
    intro e; rw [e,mul_one] at hk; omega)
  have bd : b ∣ m*L := by rw [hk]; exact dvd_mul_of_dvd_right hd _
  have bl := (hb.dvd_mul.mp bd).elim (hs b hb) id
  obtain ⟨i,hi⟩ := bl
  obtain ⟨j,hj⟩ := hd
  have hi' : 0 < i := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hi; omega)
  refine ⟨i,hi',?_,j,?_⟩
  · rw [hi]; exact lt_mul_of_one_lt_left hi' hb.one_lt
  · apply Nat.mul_left_cancel hb.pos
    rw [hi,hj] at hk
    convert hk using 1 <;> ring


theorem coprime_coefficient (hq : q.Prime) (hD : ¬ (q : ℤ) ∣ P^2 + 4*C)
    (hn : 0 < n) (hd : (q : ℤ) ∣ U P C n) : ¬ (q : ℤ) ∣ C := by
  intro hc
  have prime := Nat.prime_iff_prime_int.mp hq
  have hp : ¬ (q : ℤ) ∣ P := fun h =>
    hD (dvd_add (dvd_pow h (by decide)) (dvd_mul_of_dvd_right hc 4))
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => exact prime.not_dvd_one hd
  | more i _ ih =>
    rw [U.eq_3] at hd
    exact ih (by omega) ((prime.dvd_or_dvd
      ((dvd_add_left (dvd_mul_of_dvd_left hc _)).mp hd)).resolve_left hp)

/-- A primitive divisor at the sampled index lifts, retaining all power
divisibility tests, including those beyond its exact multiplicity. -/
theorem primitive_transfer (hm : 0 < m) (hL : 0 < L) (hs : Supported m L)
    (h : PrimitiveAt (V P C m) (-(-C)^m) q L) :
    PrimitiveAt P C q (m*L) ∧
    ∀ k : ℕ, (q : ℤ)^k ∣ U P C (m*L) ↔ (q : ℤ)^k ∣ U (V P C m) (-(-C)^m) L := by
  obtain ⟨hq,hD,hqL,first⟩ := h
  rw [sampled_discriminant] at hD
  have d : ¬ (q : ℤ) ∣ P^2 + 4*C := fun h => hD (dvd_mul_of_dvd_left h _)
  have e : ¬ (q : ℤ) ∣ U P C m := fun h =>
    hD (dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)
  have prime := Nat.prime_iff_prime_int.mp hq
  have full : (q : ℤ) ∣ U P C (m*L) := by
    rw [U_mul]; exact dvd_mul_of_dvd_right hqL _
  have hc := coprime_coefficient hq d (Nat.mul_pos hm hL) full
  refine ⟨⟨hq,d,full,?_⟩,?_⟩
  · intro i hi hi' hf
    have hit : ∃ r, 0 < r ∧ (q : ℤ) ∣ U P C r := ⟨i,hi,hf⟩
    let r := Nat.find hit
    have hr : 0 < r ∧ (q : ℤ) ∣ U P C r := Nat.find_spec hit
    have ri : r ≤ i := Nat.find_min' hit ⟨hi,hf⟩
    have div := first_dvd hq hc hr.1 hr.2
      (fun j hj hj' bad => Nat.find_min hit hj' ⟨hj,bad⟩) full
    obtain ⟨j,hj,hj',hdiv⟩ := missing_prime hL hs div (lt_of_le_of_lt ri hi')
    have old := dvd_trans hr.2 (U_dvd_of_index_dvd P C hdiv)
    rw [U_mul] at old
    exact first j hj hj' ((prime.dvd_or_dvd old).resolve_left e)
  · intro k
    rw [U_mul]
    exact ⟨prime.pow_dvd_of_dvd_mul_left k e, fun h => dvd_mul_of_dvd_right h _⟩

theorem odd_transfer (hm : 0 < m) (hL : 0 < L) (hs : Supported m L)
    (h : OddAt (V P C m) (-(-C)^m) q L) : OddAt P C q (m*L) := by
  obtain ⟨hprim,k,hd,hnd⟩ := h
  obtain ⟨hp,e⟩ := primitive_transfer hm hL hs hprim
  exact ⟨hp,k,(e _).mpr hd,fun h => hnd ((e _).mp h)⟩

/-- Real-root parameters in the plus-sign convention. -/
structure Regular (P C : ℤ) : Prop where
  pos : 0 < P
  ne : C ≠ 0
  cop : IsCoprime P C
  disc : 0 < P^2 + 4*C

theorem companion_step (P C : ℤ) (i : ℕ) :
    2 * V P C (i+1) = P * V P C i + (P^2+4*C) * U P C i := by
  rw [trace_eq, trace_eq, U.eq_3 P C i]
  ring

theorem regular_positive (h : Regular P C) (hm : 0 < m) :
    0 < U P C m ∧ 0 < V P C m := by
  induction m with
  | zero => omega
  | succ i ih =>
    by_cases h0 : i = 0
    · subst i; simpa [U,V] using h.pos
    obtain ⟨hu,hv⟩ := ih (by omega)
    constructor
    · linarith only [trace_eq P C i, hv, mul_pos h.pos hu]
    · linarith only [companion_step P C i, mul_pos h.pos hv, mul_pos h.disc hu]

theorem sampled_coprime (h : IsCoprime P C) (hm : 0 < m) :
    IsCoprime (V P C m) (-(-C)^m) := by
  have hc : IsCoprime (V P C m) C := by
    induction m with
    | zero => omega
    | succ i ih =>
      cases i with
      | zero => exact h
      | succ j =>
        rw [V.eq_3]
        exact (h.mul_left (ih (by omega))).add_mul_left_left _
  apply IsCoprime.neg_right
  suffices ∀ k : ℕ, IsCoprime (V P C m) ((-C)^k) from this _
  intro k
  induction k with
  | zero => exact ⟨0,1,by simp⟩
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul_right hc.neg_right

theorem regular_sample (h : Regular P C) (hm : 0 < m) :
    Regular (V P C m) (-(-C)^m) := by
  obtain ⟨hu,hv⟩ := regular_positive h hm
  refine ⟨hv, neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr h.ne)),
    sampled_coprime h.cop hm, ?_⟩
  rw [sampled_discriminant]
  exact mul_pos h.disc (pow_pos hu _)

/-- The uniform base-index assertion, intentionally separate from its proof. -/
def Covers (n : ℕ) := ∀ P C : ℤ, Regular P C → ∃ q : ℕ, OddAt P C q n

/-- One base statement covers the entire family supported on its primes. -/
theorem covers_transfer (hL : 0 < L) (base : Covers L) (hm : 0 < m)
    (hs : Supported m L) : Covers (L*m) := by
  intro P C h
  obtain ⟨q,hq⟩ := base _ _ (regular_sample h hm)
  rw [mul_comm L]
  exact ⟨q, odd_transfer hm hL hs hq⟩

theorem supported_power {a : ℕ} (ha : a ∣ L) (k : ℕ) : Supported (a^k) L :=
  fun _ hq hd => dvd_trans (hq.dvd_of_dvd_pow hd) ha

theorem Supported.mul {a b : ℕ} (ha : Supported a L) (hb : Supported b L) :
    Supported (a*b) L :=
  fun q hq hd => (hq.dvd_mul.mp hd).elim (ha q hq) (hb q hq)

theorem cover21 (h : Covers 21) (i j : ℕ) : Covers (21*(3^i*7^j)) :=
  covers_transfer (by decide) h (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
    ((supported_power (by decide : 3 ∣ 21) i).mul (supported_power (by decide) j))

theorem cover42 (h : Covers 42) (i j k : ℕ) : Covers (42*(2^i*3^j*7^k)) :=
  covers_transfer (by decide) h
    (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
      (pow_pos (by decide) _))
    (((supported_power (by decide : 2 ∣ 42) i).mul
      (supported_power (by decide) j)).mul (supported_power (by decide) k))

end FirstPrimes.Lucas
