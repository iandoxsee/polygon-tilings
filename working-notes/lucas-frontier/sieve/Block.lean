import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/- Why only the last incomplete block matters for the digit test.
The lemma is stated with the elementary cardinality parity hypothesis
explicit. In the application m is a prime power with phi(m) even. -/
namespace TwoDigits
open Finset
def units (p m : ℕ) := (range m).filter (fun u => ¬ p ∣ u)

variable {p m D : ℕ}

theorem remsum (hm : 0 < m) (hp : p ∣ m) (l d : ℕ) (hl : m.Coprime l) :
    ∑ u ∈ units p m, (l*u+d)%m = ∑ u ∈ units p m, (u+d)%m := by
  let f := fun u => l*u%m
  have map : Set.MapsTo f ↑(units p m) ↑(units p m) := by
    intro u hu
    simp only [units, mem_coe, mem_filter, mem_range] at *
    refine ⟨Nat.mod_lt _ hm, fun h => hu.2 ?_⟩
    apply (hl.coprime_dvd_left hp).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_mod_of_dvd (l*u) hp]
    exact Nat.mod_eq_zero_of_dvd h
  have inj : Set.InjOn f ↑(units p m) := by
    intro x hx y hy he
    exact (Nat.ModEq.cancel_left_of_coprime hl (show l*x ≡ l*y [MOD m] from he)).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
  apply sum_nbij f (fun _ hu => map hu) inj (surjOn_of_injOn_of_card_le f map inj le_rfl)
  intro u _
  exact (Nat.mod_add_mod (l*u) m d).symm

theorem twice (hp : p ∣ m) :
    2 * (∑ u ∈ units p m, u) = m * (units p m).card := by
  let f := fun u => m-u
  have facts : ∀ u ∈ units p m, 0 < u ∧ u < m := by
    intro u hu
    have h := mem_filter.mp hu
    exact ⟨Nat.pos_of_ne_zero (by intro e; exact h.2 (e ▸ dvd_zero _)), mem_range.mp h.1⟩
  have map : Set.MapsTo f ↑(units p m) ↑(units p m) := by
    intro u hu
    obtain ⟨pos,lt⟩ := facts u hu
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by unfold f; omega), fun hd => (mem_filter.mp hu).2 ?_⟩
    have hh := Nat.dvd_sub hp hd
    rwa [show m - f u = u by unfold f; omega] at hh
  have inj : Set.InjOn f ↑(units p m) := by
    intro x hx y hy h
    have := facts x hx
    have := facts y hy
    unfold f at h
    omega
  have eq : (∑ u ∈ units p m, (m-u)) = ∑ u ∈ units p m, u :=
    sum_nbij f (fun _ h => map h) inj (surjOn_of_injOn_of_card_le f map inj le_rfl)
      (fun _ _ => rfl)
  rw [two_mul, ← eq]
  conv => lhs; lhs; rw [eq]
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ ∈ units p m, m := sum_congr rfl fun u hu =>
      Nat.add_sub_of_le (facts u hu).2.le
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]

def piece (p m l d : ℕ) := ∑ u ∈ units p m, (l*u+d)/m

theorem balance (hm : 0 < m) (hp : p ∣ m) (l d : ℕ) (hl : m.Coprime l) :
    (∑ u ∈ units p m, (u+d)%m) + m * piece p m l d =
    l * (∑ u ∈ units p m, u) + (units p m).card*d := by
  rw [← remsum hm hp l d hl, piece, mul_sum, ← sum_add_distrib]
  simp only [Nat.mod_add_div, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id]
  rw [mul_sum]

theorem fullBlock (hm : 0 < m) (hp : p ∣ m) (hc : (units p m).card % 2 = 0)
    (l t d : ℕ) (hl : m.Coprime l) (ht : m.Coprime t) (par : l%2=t%2) :
    piece p m l d % 2 = piece p m t d % 2 := by
  have h1 := balance hm hp l d hl
  have h2 := balance hm hp t d ht
  have eq : 2 * piece p m l d + t * (units p m).card =
      2 * piece p m t d + l * (units p m).card := by
    apply Nat.eq_of_mul_eq_mul_left hm
    rw [mul_add, mul_add, mul_left_comm m 2, mul_left_comm m 2,
        mul_left_comm m t, mul_left_comm m l, ← twice hp]
    rw [mul_left_comm t 2, mul_left_comm l 2]
    omega
  obtain ⟨z,hz⟩ := Nat.dvd_of_mod_eq_zero hc
  rw [hz, mul_left_comm t 2, mul_left_comm l 2] at eq
  have em : (t*z)%2 = (l*z)%2 := by rw [Nat.mul_mod, Nat.mul_mod l, par]

  omega

theorem digitFloor (hD : 0 < D) (l j : ℕ) :
    ((1 + l*D)*j)/(D*m) = (l*j + j/D)/m := by
  rw [← Nat.div_div_eq_div_mul, show (1+l*D)*j = D*(l*j)+j by ring,
    Nat.mul_add_div hD]
#print axioms fullBlock
#print axioms digitFloor
end TwoDigits
