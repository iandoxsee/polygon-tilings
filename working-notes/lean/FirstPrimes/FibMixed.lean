import FirstPrimes.FibSmall
import Mathlib.Tactic.Positivity

/-! Mixed powers of 2, 3 and 5. Each polynomial certificate is checked by ring.
All modular tests are kernel computations on small finite rings. -/
namespace FirstPrimes.FibMixed
open Lucas

set_option maxHeartbeats 1600000

private theorem enough_factor {A B P C X Y : ℤ} {N : ℕ}
    (hn : 0 < N) (fact : U P C N = B * A)
    (old : ∀ i : ℕ, 0 < i → i < N → i ∣ N → U P C i ∣ B)
    (bez : X*A+Y*((P^2+4*C)*B) = N)
    (hm : N ∣ 30) (h3 : ¬(3:ℤ) ∣ A) (h5 : ¬(5:ℤ) ∣ A)
    (ns : ¬ SquareClass 2 A.natAbs) : ∃ q, OddAt P C q N := by
  obtain ⟨q,k,hq,h2,d,nd⟩ := int_outside Nat.prime_two ns
  have ha : (q : ℤ) ∣ A := dvd_trans (dvd_pow_self _ (by omega)) d
  refine ⟨q, odd_factor hn hq fact d nd ?_ old⟩
  intro bad
  have hh : (q : ℤ) ∣ N := by
    rw [← bez]
    exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right bad _)
  have hd := dvd_trans (Int.natCast_dvd_natCast.mp hh) hm
  have test : ∀ t : Fin 31, t.val.Prime → t.val ∣ 30 →
      t.val = 2 ∨ t.val = 3 ∨ t.val = 5 := by decide
  have lt := Nat.le_of_dvd (by decide) hd
  have r : q = 2 ∨ q = 3 ∨ q = 5 := test ⟨q,by omega⟩ hq hd
  rcases r with rfl|rfl|rfl
  · exact h2 rfl
  · exact h3 ha
  · exact h5 ha


def A15p (x : ℤ) := x^8 + 9*x^6 + 26*x^4 + 24*x^2 + 1
def B15p (x : ℤ) := x^6 + 4*x^4 + 4*x^2 + 1

set_option maxHeartbeats 2000000 in
theorem fac15p (x : ℤ) : U x 1 15 = B15p x * A15p x := by
  rw [show 15 = 5*3 by rfl, U_mul]
  simp [U,V,A15p,B15p]
  ring

set_option maxHeartbeats 2000000 in
theorem bez15p (x : ℤ) :
    (x^6 + 7*x^4 + 8*x^2 - 1) * A15p x +
    (-x^6 - 8*x^4 - 13*x^2 + 4) * ((x^2+4*1)*B15p x) = (15 : ℕ) := by
  unfold A15p B15p
  ring

theorem old15p (x : ℤ) (i : ℕ) (hi : 0 < i) (lt : i < 15) (hd : i ∣ 15) :
    U x 1 i ∣ B15p x := by
  have test : ∀ j : Fin 15, 0 < j.val → j.val ∣ 15 → j.val ∣ 5 ∨ j.val ∣ 3 := by decide
  rcases test ⟨i,lt⟩ hi hd with h|h
  · apply dvd_trans (U_dvd_of_index_dvd _ _ h)
    refine ⟨x^2 + 1,?_⟩
    simp [B15p,U]
    ring
  · apply dvd_trans (U_dvd_of_index_dvd _ _ h)
    refine ⟨x^4 + 3*x^2 + 1,?_⟩
    simp [B15p,U]
    ring

def A30p (x : ℤ) := x^8 + 7*x^6 + 14*x^4 + 8*x^2 + 1
def B30p (x : ℤ) := x^21 + 21*x^19 + 190*x^17 + 968*x^15 + 3045*x^13 + 6096*x^11 + 7711*x^9 + 5895*x^7 + 2458*x^5 + 440*x^3 + 15*x

set_option maxHeartbeats 2000000 in
theorem fac30p (x : ℤ) : U x 1 30 = B30p x * A30p x := by
  rw [show 30 = 10*3 by rfl, U_mul]
  simp [U,V,A30p,B30p]
  ring

set_option maxHeartbeats 2000000 in
theorem bez30p (x : ℤ) :
    (-4*x^22 - 93*x^20 - 942*x^18 - 5446*x^16 - 19770*x^14 - 46674*x^12 - 71668*x^10 - 69297*x^8 - 38946*x^6 - 10540*x^4 - 720*x^2 + 30) * A30p x +
    (4*x^7 + 21*x^5 + 28*x^3 + 8*x) * ((x^2+4*1)*B30p x) = (30 : ℕ) := by
  unfold A30p B30p
  ring

theorem old30p (x : ℤ) (i : ℕ) (hi : 0 < i) (lt : i < 30) (hd : i ∣ 30) :
    U x 1 i ∣ B30p x := by
  have test : ∀ j : Fin 30, 0 < j.val → j.val ∣ 30 → j.val ∣ 15 ∨ j.val ∣ 10 ∨ j.val ∣ 6 := by decide
  rcases test ⟨i,lt⟩ hi hd with h|h|h
  · apply dvd_trans (U_dvd_of_index_dvd _ _ h)
    refine ⟨x^7 + 8*x^5 + 20*x^3 + 15*x,?_⟩
    rw [show 15 = 5*3 by rfl, U_mul]
    simp [B30p,U,V]
    ring
  · apply dvd_trans (U_dvd_of_index_dvd _ _ h)
    refine ⟨x^12 + 13*x^10 + 65*x^8 + 155*x^6 + 175*x^4 + 76*x^2 + 3,?_⟩
    simp [B30p,U]
    ring
  · apply dvd_trans (U_dvd_of_index_dvd _ _ h)
    refine ⟨x^16 + 17*x^14 + 119*x^12 + 441*x^10 + 924*x^8 + 1077*x^6 + 631*x^4 + 140*x^2 + 5,?_⟩
    simp [B30p,U]
    ring

def A30m (x : ℤ) := x^8 - 7*x^6 + 14*x^4 - 8*x^2 + 1
def B30m (x : ℤ) := x^21 - 21*x^19 + 190*x^17 - 968*x^15 + 3045*x^13 - 6096*x^11 + 7711*x^9 - 5895*x^7 + 2458*x^5 - 440*x^3 + 15*x

set_option maxHeartbeats 2000000 in
theorem fac30m (x : ℤ) : U x (-1) 30 = B30m x * A30m x := by
  rw [show 30 = 10*3 by rfl, U_mul]
  simp [U,V,A30m,B30m]
  ring

set_option maxHeartbeats 2000000 in
theorem bez30m (x : ℤ) :
    (4*x^22 - 93*x^20 + 942*x^18 - 5446*x^16 + 19770*x^14 - 46674*x^12 + 71668*x^10 - 69297*x^8 + 38946*x^6 - 10540*x^4 + 720*x^2 + 30) * A30m x +
    (-4*x^7 + 21*x^5 - 28*x^3 + 8*x) * ((x^2+4*(-1))*B30m x) = (30 : ℕ) := by
  unfold A30m B30m
  ring

theorem old30m (x : ℤ) (i : ℕ) (hi : 0 < i) (lt : i < 30) (hd : i ∣ 30) :
    U x (-1) i ∣ B30m x := by
  have test : ∀ j : Fin 30, 0 < j.val → j.val ∣ 30 → j.val ∣ 15 ∨ j.val ∣ 10 ∨ j.val ∣ 6 := by decide
  rcases test ⟨i,lt⟩ hi hd with h|h|h
  · apply dvd_trans (U_dvd_of_index_dvd _ _ h)
    refine ⟨x^7 - 8*x^5 + 20*x^3 - 15*x,?_⟩
    rw [show 15 = 5*3 by rfl, U_mul]
    simp [B30m,U,V]
    ring
  · apply dvd_trans (U_dvd_of_index_dvd _ _ h)
    refine ⟨x^12 - 13*x^10 + 65*x^8 - 155*x^6 + 175*x^4 - 76*x^2 + 3,?_⟩
    simp [B30m,U]
    ring
  · apply dvd_trans (U_dvd_of_index_dvd _ _ h)
    refine ⟨x^16 - 17*x^14 + 119*x^12 - 441*x^10 + 924*x^8 - 1077*x^6 + 631*x^4 - 140*x^2 + 5,?_⟩
    simp [B30m,U]
    ring

private theorem modSeven (x y : ℤ) (he : x^2 + 4 = 5*y^2) :
    (x : ZMod 7)^2 = 1 ∨ (x : ZMod 7)^2 = 2 := by
  have h := congrArg (fun t : ℤ => (t : ZMod 7)) he
  dsimp at h
  push_cast at h
  exact (show ∀ u v : ZMod 7, u^2 + 4 = 5*v^2 → u^2 = 1 ∨ u^2 = 2 by decide) _ _ h

private theorem nonsquare7 (z : ℤ) (hz : 0 ≤ z)
    (h : (z : ZMod 7) = 3 ∨ (z : ZMod 7) = 5 ∨ (z : ZMod 7) = 6) :
    ¬ SquareClass 2 z.natAbs := by
  rintro ⟨y,hy⟩
  have he := Int.natAbs_of_nonneg hz
  have test : ∀ v w : ZMod 7, w = 3 ∨ w = 5 ∨ w = 6 → ¬ (w = v^2 ∨ w = 2*v^2) := by decide
  apply test y z h
  rcases hy with e|e <;> rw [e] at he <;> rw [← he] <;> push_cast
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem base15p (x y : ℤ) (he : x^2 + 4 = 5*y^2) : ∃ q, OddAt x 1 q 15 := by
  apply enough_factor (by decide) (fac15p x) (old15p x) (bez15p x) (by decide)
  · intro hq
    have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hq
    unfold A15p at ht
    push_cast at ht
    exact (show ∀ v : ZMod 3, v^8+9*v^6+26*v^4+24*v^2+1 ≠ 0 by decide) _ ht
  · intro hq
    have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hq
    unfold A15p at ht
    push_cast at ht
    have hu := congrArg (fun t : ℤ => (t : ZMod 5)) he
    dsimp at hu
    push_cast at hu
    exact (show ∀ v w : ZMod 5, v^2+4 = 5*w^2 → v^8+9*v^6+26*v^4+24*v^2+1 ≠ 0 by decide) _ _ hu ht
  · apply nonsquare7
    · unfold A15p
      positivity
    · unfold A15p
      push_cast
      exact (show ∀ v : ZMod 7, v^2 = 1 ∨ v^2 = 2 →
        v^8+9*v^6+26*v^4+24*v^2+1 = 3 ∨ v^8+9*v^6+26*v^4+24*v^2+1 = 5 ∨
        v^8+9*v^6+26*v^4+24*v^2+1 = 6 by decide) _ (modSeven x y he)

theorem base30p (x y : ℤ) (he : x^2 + 4 = 5*y^2) : ∃ q, OddAt x 1 q 30 := by
  apply enough_factor (by decide) (fac30p x) (old30p x) (bez30p x) (by decide)
  · intro hq
    have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hq
    unfold A30p at ht
    push_cast at ht
    exact (show ∀ v : ZMod 3, v^8+7*v^6+14*v^4+8*v^2+1 ≠ 0 by decide) _ ht
  · intro hq
    have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hq
    unfold A30p at ht
    push_cast at ht
    exact (show ∀ v : ZMod 5, v^8+7*v^6+14*v^4+8*v^2+1 ≠ 0 by decide) _ ht
  · apply nonsquare7
    · unfold A30p
      positivity
    · unfold A30p
      push_cast
      exact (show ∀ v : ZMod 7, v^2 = 1 ∨ v^2 = 2 →
        v^8+7*v^6+14*v^4+8*v^2+1 = 3 ∨ v^8+7*v^6+14*v^4+8*v^2+1 = 5 ∨
        v^8+7*v^6+14*v^4+8*v^2+1 = 6 by decide) _ (modSeven x y he)

theorem base30m (x : ℤ) (h : 3 ≤ x) : ∃ q, OddAt x (-1) q 30 := by
  apply enough_factor (by decide) (fac30m x) (old30m x) (bez30m x) (by decide)
  · intro hq
    have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hq
    unfold A30m at ht
    push_cast at ht
    exact (show ∀ v : ZMod 3, v^8-7*v^6+14*v^4-8*v^2+1 ≠ 0 by decide) _ ht
  · intro hq
    have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hq
    unfold A30m at ht
    push_cast at ht
    exact (show ∀ v : ZMod 5, v^8-7*v^6+14*v^4-8*v^2+1 ≠ 0 by decide) _ ht

  · let t := 2*x^4-7*x^2+1
    have h2 : 9 ≤ x^2 := by nlinarith
    have h4 : 9*x^2 ≤ x^4 := by nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg x)]
    have hp : 0 < t := by unfold t; linarith
    have low : t^2 < 4*A30m x := by unfold t A30m; nlinarith
    have high : 4*A30m x < (t+1)^2 := by unfold t A30m; nlinarith
    have ha := Int.natAbs_of_nonneg (show 0 ≤ A30m x by nlinarith [sq_nonneg t])
    rintro ⟨y,hy⟩
    rcases hy with e|e <;> rw [e] at ha <;> push_cast at ha
    · have gap : 2*(y:ℤ) ≤ t ∨ t+1 ≤ 2*(y:ℤ) := by omega
      rcases gap with le|le
      · nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 2*(y:ℤ)) le]
      · nlinarith [mul_self_le_mul_self (by omega : 0 ≤ t+1) le]
    · have hz := congrArg (fun t : ℤ => (t : ZMod 2)) ha
      dsimp [A30m] at hz
      push_cast at hz
      exact (show ∀ v w : ZMod 2, 2*w^2 ≠ v^8-7*v^6+14*v^4-8*v^2+1 by decide) _ _ hz

private theorem both (m : ℕ) (hm : 0 < m) (hs : Supported m 30) :
    ∃ q, OddAt 1 1 q (m*30) := by
  have hr : Regular 1 1 := ⟨by decide,by decide, isCoprime_one_left,by decide⟩
  have hreg := regular_sample hr hm
  have hd := sampled_discriminant (1 : ℤ) 1 m
  have hh : ∃ q, OddAt (V (1:ℤ) 1 m) (-(-1)^m) q 30 := by
    rcases Nat.even_or_odd m with e|e
    · rw [e.neg_one_pow] at hreg ⊢
      apply base30m
      have hp := hreg.pos
      have ht := hreg.disc
      nlinarith
    · rw [e.neg_one_pow,neg_neg] at hd ⊢
      apply base30p _ (U 1 1 m)
      linarith
  obtain ⟨q,hq⟩ := hh
  exact ⟨q,odd_transfer hm (by decide) hs hq⟩

theorem powers (a b c : ℕ) : ∃ q, OddAt 1 1 q (2^a*3^(b+1)*5^(c+1)) := by
  cases a with
  | zero =>
    let m := 3^b * 5^c
    have hm : Odd m := (Odd.pow (by decide : Odd (3:ℕ))).mul
      (Odd.pow (by decide : Odd (5:ℕ)))
    have hs : Supported m 15 := (supported_power (by decide : 3 ∣ 15) b).mul
      (supported_power (by decide) c)
    have hd := sampled_discriminant (1 : ℤ) 1 m
    rw [hm.neg_one_pow,neg_neg] at hd
    obtain ⟨q,hq⟩ := base15p (V 1 1 m) (U 1 1 m) (by linarith)
    rw [show 2^0*3^(b+1)*5^(c+1) = m*15 by unfold m;ring]
    refine ⟨q,odd_transfer (by unfold m; positivity) (by decide) hs ?_⟩
    rw [hm.neg_one_pow,neg_neg]
    exact hq
  | succ a =>
    rw [show 2^(a+1)*3^(b+1)*5^(c+1) = 2^a*3^b*5^c*30 by ring]
    exact both _ (by positivity) (((supported_power (by decide : 2 ∣ 30) a).mul
      (supported_power (by decide) b)).mul (supported_power (by decide) c))

end FirstPrimes.FibMixed
