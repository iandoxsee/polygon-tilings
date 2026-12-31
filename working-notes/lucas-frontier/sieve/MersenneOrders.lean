import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Distinct Mersenne orders in the common scalar quotient.
The ordinary lower bound strengthens to b(4b+3) when both exponents
are odd. This is sharp for successive odd exponents. The application
to the uniqueness of square components also needs the separate Gram
argument for two different components having the same scalar order.
Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.MersenneOrders

def M (r : ℕ) := 2^r-1

theorem succ_M (r : ℕ) : M r + 1 = 2^r :=
  Nat.sub_add_cancel (Nat.two_pow_pos r)

theorem pos {r : ℕ} (hr : 0 < r) : 0 < M r :=
  Nat.sub_pos_of_lt (Nat.one_lt_two_pow hr.ne')

theorem gcd_M (r s : ℕ) : Nat.gcd (M r) (M s) = M (Nat.gcd r s) :=
  Nat.pow_sub_one_gcd_pow_sub_one 2 r s

/-- A lower bound on c / gcd(b,c) gives a lower bound on the lcm. -/
private theorem transfer {r s a : ℕ} (hr : 0 < r)
    (h : M (Nat.gcd r s) * a ≤ M s) :
    M r * a ≤ Nat.lcm (M r) (M s) := by
  apply le_of_mul_le_mul_left _ (Nat.gcd_pos_of_pos_left (M s) (pos hr))
  rw [Nat.gcd_mul_lcm, gcd_M,mul_left_comm]
  exact Nat.mul_le_mul_left _ h

/-- Distinct positive exponent orders have lcm strictly above the
square of the smaller one. -/
theorem lcm_lower {r s : ℕ} (hr : 0 < r) (h : r < s) :
    M r * (M r + 2) ≤ Nat.lcm (M r) (M s) := by
  apply transfer hr
  have hd := Nat.dvd_sub (Nat.gcd_dvd_right r s) (Nat.gcd_dvd_left r s)
  have hg := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd
  have hgr := Nat.le_of_dvd hr (Nat.gcd_dvd_left r s)
  have g_le_b : M (Nat.gcd r s) ≤ M r :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) hgr) _
  have bound : (M r+1)*(M (Nat.gcd r s)+1) ≤ M s+1 := by
    rw [succ_M,succ_M,succ_M,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  nlinarith only [bound, g_le_b]

/-- If the exponents are odd, their gap is at least twice their gcd. -/
theorem odd_gap {r s : ℕ} (hr : Odd r) (hs : Odd s) (h : r < s) :
    r + 2*Nat.gcd r s ≤ s := by
  have hd := Nat.dvd_sub (Nat.gcd_dvd_right r s) (Nat.gcd_dvd_left r s)
  obtain ⟨k,hk⟩ := hd
  have ho : Odd (Nat.gcd r s) := Odd.of_dvd_nat hr (Nat.gcd_dvd_left r s)
  rw [Nat.odd_iff] at hr hs ho
  have h2 : 2 ≤ k := by
    by_contra ht
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl|rfl <;> simp only [mul_zero,mul_one] at hk <;> omega
  have := Nat.mul_le_mul_left (Nat.gcd r s) h2
  omega

theorem odd_lcm_lower {r s : ℕ} (hr : Odd r) (hs : Odd s) (h : r < s) :
    M r * (4*M r + 3) ≤ Nat.lcm (M r) (M s) := by
  have hr0 : 0 < r := by rw [Nat.odd_iff] at hr; omega
  apply transfer hr0
  have hg := pos (Nat.gcd_pos_of_pos_left s hr0)
  have bound : (M r+1)*(M (Nat.gcd r s)+1)^2 ≤ M s+1 := by
    rw [succ_M,succ_M,succ_M,← pow_mul,← pow_add,mul_comm (Nat.gcd r s) 2]
    exact Nat.pow_le_pow_right (by decide) (odd_gap hr hs h)
  have hsq : 4*M (Nat.gcd r s) ≤ (M (Nat.gcd r s)+1)^2 := by
    nlinarith only [Nat.pow_two (M (Nat.gcd r s)), hg]
  nlinarith only [Nat.mul_le_mul_left (M r+1) hsq,bound,hg]

theorem consecutive_odd {r : ℕ} (hr : Odd r) :
    Nat.lcm (M r) (M (r+2)) = M r * (4*M r + 3) := by
  have hs : Odd (r+2) := by rw [Nat.odd_iff] at *; omega
  apply le_antisymm _ (odd_lcm_lower hr hs (by omega))
  have h : M (r+2) = 4*M r + 3 := by
    have hh := succ_M (r+2)
    rw [pow_add, ← succ_M r] at hh
    nlinarith
  rw [← h]
  apply Nat.le_of_dvd (Nat.mul_pos (pos (by rw [Nat.odd_iff] at hr; omega)) (pos (by omega)))
  exact Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)

/-- The common scalar quotient divides the group order d, prime to 3.
This forces every candidate exponent to be odd. -/
theorem odd_order_exp {r D : ℕ} (h : M r ∣ D) (h3 : ¬ 3 ∣ D) : Odd r := by
  rcases Nat.even_or_odd r with ⟨k,hk⟩|ho
  · exfalso
    apply h3
    apply dvd_trans _ h
    rw [← ZMod.natCast_eq_zero_iff]
    have hh := congrArg (fun n : ℕ => (n : ZMod 3)) (succ_M r)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hh
    rw [hk, ← two_mul, pow_mul, show (2:ZMod 3)^2=1 by decide,one_pow] at hh
    rw [hk, ← two_mul]
    exact add_right_cancel (hh.trans (zero_add _).symm)
  · exact ho

/-- Two scalar orders dividing D agree once each satisfies the
indicated lower bound. This is a statement about the orders only. -/
theorem common_index {r s D : ℕ} (hD : 0 < D) (h3 : ¬3 ∣ D)
    (hr : M r ∣ D) (hs : M s ∣ D)
    (lr : D < M r * (4*M r + 3)) (ls : D < M s * (4*M s + 3)) :
    r = s := by
  have orr := odd_order_exp hr h3
  have ors := odd_order_exp hs h3
  rcases lt_trichotomy r s with h|h|h
  · exact (not_lt.mpr ((odd_lcm_lower orr ors h).trans
      (Nat.le_of_dvd hD (Nat.lcm_dvd hr hs))) lr).elim
  · exact h
  · exact (not_lt.mpr ((odd_lcm_lower ors orr h).trans
      (Nat.le_of_dvd hD (Nat.lcm_dvd hs hr))) ls).elim

/-- No power of Frobenius is inversion on a surviving nontrivial
Mersenne order. No assumption about generators modulo the order. -/
theorem no_inverse {r : ℕ} (hr : Odd r) (hb : 2 < M r) (i : ℕ) :
    (2 : ZMod (M r))^i ≠ -1 := by
  have h : (2 : ZMod (M r))^r = 1 := by
    have hh := congrArg (fun n : ℕ => (n : ZMod (M r))) (succ_M r)
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
      ZMod.natCast_self,zero_add] using hh.symm
  intro hi
  have he : (-1 : ZMod (M r)) = 1 := by
    calc (-1 : ZMod (M r)) = (-1)^r := hr.neg_one_pow.symm
         _ = ((2 : ZMod (M r))^i)^r := by rw [hi]
         _ = 1 := by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]
  have h₂ : ((2:ℕ) : ZMod (M r)) = 0 := by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two]
    exact (neg_eq_iff_add_eq_zero.mp he)
  exact (not_le.mpr hb) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h₂))

#print axioms lcm_lower
#print axioms odd_gap
#print axioms odd_lcm_lower
#print axioms consecutive_odd
#print axioms odd_order_exp
#print axioms common_index
#print axioms no_inverse

end FirstPrimes.MersenneOrders
