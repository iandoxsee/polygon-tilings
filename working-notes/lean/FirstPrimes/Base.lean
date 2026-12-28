import FirstPrimes.SquareClass

/-! Exact reduction of the 21 and 42 families to the two Diophantine
exclusions. Each Bezout certificate is checked by the ring tactic. -/
namespace FirstPrimes.Paired
open Lucas

variable {R : Type} [CommRing R]

def a21 (p c : R) :=
  p^12 + 13*p^10*c + 64*p^8*c^2 + 146*p^6*c^3 + 148*p^4*c^4 + 48*p^2*c^5 + c^6

def a42 (p c : R) :=
  p^12 + 11*p^10*c + 44*p^8*c^2 + 78*p^6*c^3 + 60*p^4*c^4 + 16*p^2*c^5 + c^6

def u3 (p c : R) := p^2+c
def v3 (p c : R) := p^2+3*c
def u7 (p c : R) := p^6+5*p^4*c+6*p^2*c^2+c^3
def v7 (p c : R) := p^6+7*p^4*c+14*p^2*c^2+7*c^3
def b21 (p c : R) := u3 p c * u7 p c
def b42 (p c : R) := b21 p c * a21 p c * p * v3 p c * v7 p c

variable (p c : R)
theorem U3 : U p c 3 = u3 p c := by simp [U,u3]; ring
theorem U7 : U p c 7 = u7 p c := by simp [U,u7]; ring
theorem V3 : V p c 3 = p*v3 p c := by simp [V,v3]; ring
theorem V7 : V p c 7 = p*v7 p c := by simp [V,v7]; ring
theorem split21 : U p c 21 = b21 p c * a21 p c := by
  rw [show 21 = 7*3 by rfl, U_mul, U3, U7, V7]
  unfold b21 a21 u3 u7 v7
  ring

theorem split42 : U p c 42 = b42 p c * a42 p c := by
  have V21 : V p c 21 = p * v3 p c * v7 p c * a42 p c := by
    rw [show 21 = 7*3 by rfl, V_mul, V3, V7]
    unfold v3 v7 a42
    ring
  rw [show 42 = 21*2 by rfl, U_mul, split21, V21]
  simp only [U.eq_3,U.eq_2,U.eq_1]
  unfold b42
  ring

set_option maxHeartbeats 2000000 in
theorem bez21 :
    a21 p c * (-p^8-9*p^6*c-26*p^4*c^2-32*p^2*c^3-11*c^4) +
    ((p^2+4*c)*b21 p c) * (p^10+12*p^8*c+52*p^6*c^2+101*p^4*c^3+82*p^2*c^4+8*c^5)
    = 21*c^10 := by
  unfold a21 b21 u3 u7
  ring

set_option maxHeartbeats 3000000 in
theorem bez42 :
    a42 p c * (p * (11*p^28 + 330*p^26*c + 4458*p^24*c^2 + 35814*p^22*c^3 +
      190311*p^20*c^4 + 703794*p^18*c^5 + 1855357*p^16*c^6 + 3511764*p^14*c^7 +
      4742739*p^12*c^8 + 4481168*p^10*c^9 + 2856282*p^8*c^10 + 1154274*p^6*c^11 +
      264488*p^4*c^12 + 27006*p^2*c^13 + 546*c^14)) +
    ((p^2+4*c)*b42 p c) * (-11*p^10-88*p^8*c-234*p^6*c^2-240*p^4*c^3-80*p^2*c^4-6*c^5)
    = 42*c^20*p := by
  unfold a42 b42 b21 a21 u3 u7 v3 v7
  ring

variable {P C : ℤ}
theorem old21 (i : ℕ) (pos : 0 < i) (lt : i < 21) (d : i ∣ 21) : U P C i ∣ b21 P C := by
  have test : ∀ j : Fin 21, 0 < j.val → j.val ∣ 21 → j.val ∣ 3 ∨ j.val ∣ 7 := by decide
  unfold b21
  rw [← U3, ← U7]
  rcases test ⟨i,lt⟩ pos d with h|h
  · exact dvd_mul_of_dvd_left (U_dvd_of_index_dvd P C h) _
  · exact dvd_mul_of_dvd_right (U_dvd_of_index_dvd P C h) _

theorem old42 (i : ℕ) (pos : 0 < i) (lt : i < 42) (d : i ∣ 42) : U P C i ∣ b42 P C := by
  have test : ∀ j : Fin 42, 0 < j.val → j.val ∣ 42 →
      j.val ∣ 21 ∨ j.val ∣ 14 ∨ j.val ∣ 6 := by decide
  rcases test ⟨i,lt⟩ pos d with h|h|h
  · apply dvd_trans (U_dvd_of_index_dvd P C h)
    exact ⟨P*v3 P C*v7 P C,by rw [split21];unfold b42;ring⟩
  · apply dvd_trans (U_dvd_of_index_dvd P C h)
    refine ⟨u3 P C*a21 P C*v3 P C,?_⟩
    rw [show 14 = 7*2 by rfl, U_mul, U7,V7]
    simp only [U.eq_3,U.eq_2,U.eq_1]
    unfold b42 b21
    ring
  · apply dvd_trans (U_dvd_of_index_dvd P C h)
    refine ⟨u7 P C*a21 P C*v7 P C,?_⟩
    rw [show 6 = 3*2 by rfl, U_mul,U3,V3]
    simp only [U.eq_3,U.eq_2,U.eq_1]
    unfold b42 b21
    ring

def atom (twice : Bool) (x y : R) := if twice then a42 x y else a21 x y

theorem axes (b : Bool) : atom b p 0 = p^12 ∧ atom b 0 c = c^6 := by
  cases b <;> simp [atom,a21,a42]

set_option maxHeartbeats 1400000 in
theorem small (q : ℕ) (hq : q = 2 ∨ q = 3) (b : Bool) (x y : ZMod q)
    (h : atom b x y = 0) : x = 0 ∧ y = 0 := by
  rcases hq with rfl|rfl
  · revert b x y; decide
  · revert b x y; decide

theorem clean {q : ℕ} (h : Regular P C) (hq : q.Prime) (hne : q ≠ 7)
    (b : Bool) (ha : (q : ℤ) ∣ atom b P C) :
    ¬ (q : ℤ) ∣ P ∧ ¬ (q : ℤ) ∣ C ∧ ¬ (q : ℤ) ∣ 42 := by
  have hp := Nat.prime_iff_prime_int.mp hq
  have nz : ¬ ((q : ℤ) ∣ P ∧ (q : ℤ) ∣ C) :=
    fun e => hp.not_unit (h.cop.isUnit_of_dvd' e.1 e.2)
  have cast : atom b (P : ZMod q) (C : ZMod q) = 0 := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha
    cases b <;> simp [atom,a21,a42] at e ⊢ <;> exact e
  refine ⟨?_,?_,?_⟩
  · intro bad
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr bad,(axes (P : ZMod q) (C : ZMod q) b).2] at cast
    apply nz
    exact ⟨bad,hp.dvd_of_dvd_pow ((ZMod.intCast_zmod_eq_zero_iff_dvd (C^6) q).mp
      (by push_cast;exact cast))⟩
  · intro bad
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr bad,(axes (P : ZMod q) (C : ZMod q) b).1] at cast
    exact nz ⟨hp.dvd_of_dvd_pow ((ZMod.intCast_zmod_eq_zero_iff_dvd (P^12) q).mp
      (by push_cast;exact cast)),bad⟩
  · intro bad
    have hd : q ∣ 42 := Int.natCast_dvd_natCast.mp bad
    have test : ∀ i : Fin 43, i.val.Prime → i.val ∣ 42 → i.val ≠ 7 →
      i.val = 2 ∨ i.val = 3 := by decide
    have e := small q (test ⟨q,by have := Nat.le_of_dvd (by decide : 0 < 42) hd; omega⟩ hq hd hne)
      b _ _ cast
    exact nz ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e.1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e.2⟩

/-- The precise residual Diophantine problem, with both signs of C allowed. -/
def Excludes (b : Bool) := ∀ P C : ℤ, Regular P C →
    ¬ SquareClass 7 (atom b P C).natAbs

theorem base21 (ex : Excludes false) : Covers 21 := by
  intro P C h
  obtain ⟨q,k,hq,ne,d,nd⟩ := int_outside Nat.prime_seven (ex P C h)
  have hp := Nat.prime_iff_prime_int.mp hq
  have qa := dvd_trans (dvd_pow_self _ (by omega)) d
  obtain ⟨_,hc,h42⟩ := clean h hq ne false qa
  have good : ¬ (q : ℤ) ∣ (P^2+4*C) * b21 P C := by
    intro bad
    have e : (q : ℤ) ∣ 21*C^10 := by
      rw [← bez21]
      exact dvd_add (dvd_mul_of_dvd_left qa _) (dvd_mul_of_dvd_left bad _)
    have q21 := (hp.dvd_or_dvd e).resolve_right (fun z => hc (hp.dvd_of_dvd_pow z))
    exact h42 (dvd_trans q21 (by decide : (21 : ℤ) ∣ 42))
  exact ⟨q,odd_factor (by decide) hq (split21 P C) d nd good old21⟩

theorem base42 (ex : Excludes true) : Covers 42 := by
  intro P C h
  obtain ⟨q,k,hq,ne,d,nd⟩ := int_outside Nat.prime_seven (ex P C h)
  have hp := Nat.prime_iff_prime_int.mp hq
  have qa := dvd_trans (dvd_pow_self _ (by omega)) d
  obtain ⟨hP,hc,h42⟩ := clean h hq ne true qa
  have good : ¬ (q : ℤ) ∣ (P^2+4*C) * b42 P C := by
    intro bad
    have e : (q : ℤ) ∣ 42*C^20*P := by
      rw [← bez42]
      exact dvd_add (dvd_mul_of_dvd_left qa _) (dvd_mul_of_dvd_left bad _)
    have q42 := (hp.dvd_or_dvd e).resolve_right hP
    exact h42 ((hp.dvd_or_dvd q42).resolve_right (fun z => hc (hp.dvd_of_dvd_pow z)))
  exact ⟨q,odd_factor (by decide) hq (split42 P C) d nd good old42⟩

theorem families (h21 : Excludes false) (h42 : Excludes true) (a i j : ℕ) :
    Covers (2^a * 3^(i+1) * 7^(j+1)) := by
  cases a with
  | zero =>
    convert cover21 (base21 h21) i j using 1
    ring
  | succ a =>
    convert cover42 (base42 h42) a i j using 1
    ring

end FirstPrimes.Paired
