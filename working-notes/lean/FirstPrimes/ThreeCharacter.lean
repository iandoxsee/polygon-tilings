import FirstPrimes.AuxiliaryThree
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.LinearCombination

/-! Restrict J to the gcd class d = n/q parameterized by its residue modulo q. -/
namespace FirstPrimes.ThreeCharacter
open FirstPrimes.Adjacent Finset
variable {q : ℕ} [Fact q.Prime]

def bit (u : ZMod q) : Bit := if quadraticChar (ZMod q) u = -1 then 1 else 0

theorem preimage (h3 : (3 : ZMod q) ≠ 0) (x : ZMod q)
    (h0 : x ≠ 0) (h2 : x ≠ 2) (hx : x ≠ 3) :
    ∃ y : ZMod q, y ≠ 0 ∧ y+1 ≠ 0 ∧ y-2 ≠ 0 ∧ 3*y/(y+1) = x := by
  let y := x / (3-x)
  have hy : y * (3-x) = x := div_mul_cancel₀ x (sub_ne_zero.mpr (Ne.symm hx))
  have he : y+1 ≠ 0 := by
    intro eq
    apply h3
    linear_combination (3-x)*eq - hy
  refine ⟨y, ?_, he, ?_, (div_eq_iff he).mpr ?_⟩
  · intro eq
    apply h0
    rw [← hy, eq, zero_mul]
  · intro eq
    apply h2
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ h3
    linear_combination (3-x)*eq - hy
  · linear_combination hy

theorem avoid (hq : 7 ≤ q) (a : ZMod q) (ha : a ≠ 0) :
    ∃ x : ZMod q, x ≠ 0 ∧ x ≠ 2 ∧ x ≠ 3 ∧ a*x ≠ 2 ∧ a*x ≠ 3 := by
  classical
  let S : Finset (ZMod q) := {0,2,3,2/a,3/a}
  have bound : S.card ≤ 5 := by
    unfold S
    repeat' (apply (card_insert_le _ _).trans; apply Nat.succ_le_succ)
    simp
  have h : S.card < (univ : Finset (ZMod q)).card := by
    rw [card_univ, ZMod.card]
    omega
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card h
  simp only [S, mem_insert, mem_singleton, not_or] at hx
  obtain ⟨e,f,g,h,i⟩ := hx
  refine ⟨x,e,f,g,?_,?_⟩
  · intro eq
    exact h ((eq_div_iff ha).mpr (by rw [mul_comm, eq]))
  · intro eq
    exact i ((eq_div_iff ha).mpr (by rw [mul_comm, eq]))

/-- Restrictions of (1) with exceptional bit one and of (7) are incompatible. -/
theorem impossible (hq : 7 ≤ q) (J : ZMod q → Bit)
    (twist : ∀ a x : ZMod q, a ≠ 0 → x ≠ 0 → J (a*x) + J x = bit a)
    (eq7 : ∀ y : ZMod q, y ≠ 0 → y+1 ≠ 0 → y-2 ≠ 0 →
      J (3*y/(y+1)) = J (6*y/(y-2)) + J (3*y/(y-2))) : False := by
  have h2 : (2 : ZMod q) ≠ 0 := by
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 q).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have h3 : (3 : ZMod q) ≠ 0 := by
    simpa using (mt (ZMod.natCast_eq_zero_iff 3 q).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have val (x : ZMod q) (e : x ≠ 0) (f : x ≠ 2) (g : x ≠ 3) : J x = bit (2 : ZMod q) := by
    obtain ⟨y, hy, h, k, rfl⟩ := preimage h3 x e f g
    rw [eq7 y hy h k, show 6*y/(y-2) = 2*(3*y/(y-2)) by ring]
    exact twist _ _ h2 (div_ne_zero (mul_ne_zero h3 hy) k)
  obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one' (F := ZMod q)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  obtain ⟨x,e,f,g,h,i⟩ := avoid hq (u : ZMod q) u.ne_zero
  have ht := twist _ _ u.ne_zero e
  rw [val _ (mul_ne_zero u.ne_zero e) h i, val x e f g, show bit (u : ZMod q) = 1 by
    simp [bit,hu]] at ht
  exact (show ∀ b : Bit, b+b ≠ 1 by decide) _ ht

end FirstPrimes.ThreeCharacter
