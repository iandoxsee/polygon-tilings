import LatticeGauss
import Mathlib.Tactic.LinearCombination

/-! Odd trace obstructs a signed square norm at valuation four.
This lemma uses no restriction on the number of conjugates.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.NormDigit
open Finset
variable {R ι : Type} [CommRing R]

theorem expansion (w x : ι → R) (odd : ∀ i, (2:R) ∣ w i-1) (s : Finset ι) :
    (2:R) ∣ (∏ i ∈ s, w i)-1 ∧
    (8:R) ∣ (∏ i ∈ s, (w i+4*x i)) - (∏ i ∈ s, w i) - 4*∑ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ih
    obtain ⟨c,hc⟩ := odd i
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    constructor
    · refine ⟨w i*a+c,?_⟩
      linear_combination w i*ha + hc
    · refine ⟨(w i+4*x i)*b + x i*a + (c+2*x i)*(∑ j ∈ s, x j),?_⟩
      linear_combination (w i+4*x i)*hb + 4*x i*ha + (4*∑ j ∈ s, x j)*hc

/-- Descent of divisibility by eight only requires two to be a nonunit. -/
theorem descend [IsDomain R] [CharZero R] (two : ¬ (2:R) ∣ 1)
    {z : ℤ} (k : ℕ) (div : (2:R)^k ∣ (z:R)) : (2:ℤ)^k ∣ z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have ev : 2 ∣ z := by
      by_contra no
      have e : z = 2*(z/2)+1 := by omega
      have d : (2:R) ∣ (z:R) := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) div
      have f : (z:R) = 2*((z/2:ℤ):R)+1 := by
        simpa only [Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_ofNat] using
          congrArg (fun j : ℤ => (j:R)) e
      rw [f] at d
      exact two ((dvd_add_right (dvd_mul_right _ _)).mp d)
    obtain ⟨u,rfl⟩ := ev
    rw [pow_succ',Int.cast_mul,Int.cast_ofNat] at div
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left (by norm_num : (2:R) ≠ 0)).mp div))

private theorem residue (s t z : ZMod 8) :
    (s=1 ∨ s= -1) → (t=1 ∨ t= -1) → t*z^2 ≠ s+4 := by
  revert s t z
  decide +kernel

theorem obstruction [IsDomain R] [CharZero R] (two : ¬ (2:R) ∣ 1)
    (w x : ι → R) (odd : ∀ i, (2:R) ∣ w i-1) (b : Finset ι)
    (trace : (2:R) ∣ (∑ i ∈ b, x i)-1)
    {s : ℤ} (sign : s=1 ∨ s= -1) (center : (8:R) ∣ (∏ i ∈ b, w i)-(s:R)) :
    ¬ ∃ z : ℤ, (∏ i ∈ b, (w i+4*x i))=(z:R)^2 ∨
        (∏ i ∈ b, (w i+4*x i))= -(z:R)^2 := by
  rintro ⟨z,h⟩
  obtain ⟨t,ht,eq⟩ : ∃ t : ℤ, (t=1 ∨ t= -1) ∧
      (∏ i ∈ b, (w i+4*x i))=(t:R)*(z:R)^2 := by
    rcases h with h|h
    · exact ⟨1,Or.inl rfl,by simpa using h⟩
    · exact ⟨-1,Or.inr rfl,by simpa using h⟩
  have div : (2:R)^3 ∣ ((t*z^2-(s+4):ℤ):R) := by
    obtain ⟨a,ha⟩ := trace
    obtain ⟨c,hc⟩ := center
    obtain ⟨u,hu⟩ := (expansion w x odd b).2
    refine ⟨u+c+a,?_⟩
    push_cast
    linear_combination hu + hc + 4*ha - eq
  have d := descend two 3 div
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (t*z^2-(s+4)) 8).mpr
    (by norm_num at d ⊢; exact d)
  push_cast at e
  exact residue s t z (by rcases sign with rfl|rfl <;> simp)
    (by rcases ht with rfl|rfl <;> simp) (sub_eq_zero.mp e)

#print axioms obstruction
end FirstPrimes.NormDigit
