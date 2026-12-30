import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! An odd period cannot be covered with constant odd multiplicity by
translates of its units. Ian Doxsee used Astra 6.3 extensively.
ChatGPT and Codex assisted with formalization. -/
namespace FirstPrimes.PeriodSwitch
open scoped Classical
noncomputable section

theorem three {q a L₁ L₂ L₃ : ℕ} (bound : 8*a-1 ≤ q)
    (sum : L₁ + L₂ + L₃ = (q-1)/2) : a ≤ L₁ ∨ a ≤ L₂ ∨ a ≤ L₃ := by omega

theorem two {q a L₁ L₂ : ℕ} (bound : 4*a-1 ≤ q)
    (sum : L₁ + L₂ = (q-1)/2) : a ≤ L₁ ∨ a ≤ L₂ := by omega

variable {a : ℕ} [NeZero a]

def u (x : ZMod a) : ZMod 2 := if IsUnit x then 1 else 0

theorem u_gcd (z : ℤ) :
    u (z : ZMod a) = if Nat.gcd z.natAbs a = 1 then 1 else 0 := by
  have t := ZMod.isUnit_iff_coprime z.natAbs a
  rw [Int.cast_natAbs, Nat.coprime_iff_gcd_eq_one] at t
  unfold u
  simp only [← t]
  rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hz]
  · rw [abs_of_nonpos hz, Int.cast_neg]
    simp

theorem zero_sum (big : 3 ≤ a) : ∑ x : ZMod a, u x = 0 := by
  refine Finset.sum_ninvolution (fun x => -x) ?_ ?_ (fun _ => Finset.mem_univ _) neg_neg
  · intro x
    have h : u (-x) = u x := by simp [u]
    rw [h]
    exact CharTwo.add_self_eq_zero _
  · intro x hx eq
    have unit : IsUnit x := by
      by_contra hn
      exact hx (by simp [u,hn])
    have nh : (-1 : ZMod a) = 1 := unit.mul_right_cancel (by simp [eq])
    have hz : (↑(2 : ℕ) : ZMod a) = 0 := by
      rw [Nat.cast_ofNat,show (2 : ZMod a)=1+1 by ring]
      simpa only [nh] using neg_add_cancel (1 : ZMod a)
    have dv := (CharP.cast_eq_zero_iff (ZMod a) a (2 : ℕ)).mp hz
    have := Nat.le_of_dvd (by decide) dv
    omega

theorem translates (big : 3 ≤ a) {ι : Type} (s : Finset ι) (c : ι → ZMod a) :
    ∑ x : ZMod a, (∑ i ∈ s, u (x + c i)) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro i _
  exact (Equiv.sum_comp (Equiv.addRight (c i)) u).trans (zero_sum big)

theorem no_cover (big : 3 ≤ a) (odd : Odd a) {ι : Type} (s : Finset ι) (c : ι → ZMod a)
    (cover : ∀ x : ZMod a, (∑ i ∈ s, u (x + c i)) = 1) : False := by
  have h := translates big s c
  simp only [cover,Finset.sum_const, Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one] at h
  obtain ⟨k,hk⟩ := odd
  rw [hk, Nat.cast_add, Nat.cast_mul] at h
  rw [Nat.cast_ofNat, show (2:ZMod 2) = 0 by decide, zero_mul, zero_add, Nat.cast_one] at h
  exact one_ne_zero h

theorem no_run (big : 3 ≤ a) (odd : Odd a) {ι : Type} (s : Finset ι) (c : ι → ℤ)
    (lo : ℤ) (cover : ∀ z : ℤ, lo ≤ z → z < lo+a →
      (∑ i ∈ s, if Nat.gcd (z+c i).natAbs a = 1 then (1 : ZMod 2) else 0) = 1) : False := by
  apply no_cover big odd s (fun i => (c i : ZMod a))
  intro x
  let z : ℤ := lo + (x-(lo:ZMod a)).val
  have lt := ZMod.val_lt (x-(lo:ZMod a))
  have h := cover z (by unfold z; omega) (by unfold z; omega)
  have lift : (z : ZMod a) = x := by simp [z]
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Int.cast_add,lift] using u_gcd (a:=a) (z+c i)
#print axioms three
#print axioms two
#print axioms u_gcd
#print axioms zero_sum
#print axioms translates
#print axioms no_cover
#print axioms no_run
end
end FirstPrimes.PeriodSwitch
