import OrbitSymmetry
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Set.Card

/-!
Finite-group transfer of odd relative index. Ian Doxsee used Astra 6.3 extensively.
The index equalities and arithmetic meaning of the maps are inputs.
-/
namespace FirstPrimes.OddOrbit
open Finset Function
variable {U V W A B A₀ B₀ : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [AddCommGroup A] [AddCommGroup B] [AddCommGroup A₀] [AddCommGroup B₀]
variable {r : ℕ}

/-- The difference x - Σσⁱx at odd order on square classes is a single
difference, and at arbitrary order the same holds for r•x - Σσⁱx. -/
theorem weighted (σ : U →+ U) (x : U) (n : ℕ) :
    ∃ y : U, n • x - orbit σ n x = y - σ y := by
  refine ⟨∑ i ∈ range n, orbit σ i x, ?_⟩
  rw [map_sum, ← sum_sub_distrib]
  have telescopes (i : ℕ) : orbit σ i x - σ (orbit σ i x) = x - σ^[i] x := by
    rw [orbit_def, map_sum, ← sum_sub_distrib]
    simpa only [iterate_succ_apply'] using sum_range_sub' (fun j => σ^[j] x) i
  simp only [telescopes, sum_sub_distrib, sum_const, card_range]
  rfl

theorem moving_iff (hr : Odd r) (σ : U →+ U) (per : ∀ u, σ^[r] u = u)
    (two : ∀ u : U, u+u=0) (u : U) :
    orbit σ r u = 0 ↔ ∃ y : U, y - σ y = u := by
  constructor
  · intro hu
    obtain ⟨y,hy⟩ := weighted σ u r
    rw [odd_scalar hr _ (two _), hu, sub_zero] at hy
    exact ⟨y,hy.symm⟩
  · rintro ⟨y,rfl⟩
    rw [map_sub, orbit_right σ per, sub_self]

/-- A full digit count proves both generation and injectivity, even if
nothing about the digits on the invariant units is known. -/
theorem rank_test [Finite U] (σ : U →+ U) (L : U →+ V) (S : Set U)
    (sub : S ⊆ Set.range (fun u => u - σ u))
    (count : Nat.card U ≤ (L '' S).ncard * Nat.card (AddMonoidHom.id U - σ).ker) :
    S = Set.range (fun u => u - σ u) ∧ Set.InjOn L S := by
  let δ := AddMonoidHom.id U - σ
  have eq : Nat.card U = Nat.card δ.range * Nat.card δ.ker := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup δ.ker]
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange δ).toEquiv]
  rw [eq] at count
  have h := Nat.le_of_mul_le_mul_right count (Nat.card_pos (α := ↥δ.ker))
  change Nat.card ↥(Set.range (fun u => u - σ u)) ≤ _ at h
  rw [Nat.card_coe_set_eq] at h
  have himg : (L '' S).ncard ≤ S.ncard := Set.ncard_image_le
  exact ⟨Set.eq_of_subset_of_ncard_le sub (h.trans himg),
    Set.injOn_of_ncard_image_eq (le_antisymm himg ((Set.ncard_le_ncard sub).trans h))⟩

/-- Surjectivity modulo two lifts on a group killed by a power of two. -/
theorem lift_mod_two (i : A₀ →+ A) (exp : ∃ n : ℕ, ∀ x : A, (2^n : ℕ) • x = 0)
    (h : ∀ x, ∃ y z, x = i y + (z+z)) : Surjective i := by
  have aux (n : ℕ) (x : A) : ∃ y z, x = i y + (2^n : ℕ) • z := by
    induction n generalizing x with
    | zero => exact ⟨0,x,by simp⟩
    | succ n ih =>
      obtain ⟨y,z,hy⟩ := h x
      obtain ⟨u,v,hu⟩ := ih z
      refine ⟨y+(u+u), v, ?_⟩
      rw [hy,hu,map_add,map_add,pow_succ',mul_smul,two_smul]
      abel
  intro x
  obtain ⟨n,hn⟩ := exp
  obtain ⟨y,z,hy⟩ := aux n x
  rw [hn,add_zero] at hy
  exact ⟨y,hy.symm⟩

/-- The rank test implies surjectivity of subfield units modulo
circular units on the two-primary part. -/
theorem units_onto (hr : Odd r) (σ : A →+ A) (i : A₀ →+ A)
    (exp : ∃ n : ℕ, ∀ x : A, (2^n : ℕ) • x = 0)
    (norm : ∀ x, ∃ y, orbit σ r x = i y)
    (diff : ∀ x, ∃ z, x - σ x = z+z) : Surjective i := by
  apply lift_mod_two i exp
  intro x
  obtain ⟨y,hy⟩ := norm x
  obtain ⟨u,hu⟩ := weighted σ x r
  obtain ⟨z,hz⟩ := diff u
  obtain ⟨k,hk⟩ := hr
  rw [hy,hz,hk,add_smul,one_smul,mul_smul,two_smul] at hu
  refine ⟨y,z - k • x, ?_⟩
  apply sub_eq_zero.mp
  convert sub_eq_zero.mpr hu using 1
  abel

theorem odd_injective (hr : Odd r)
    (exp : ∃ n : ℕ, ∀ x : B, (2^n : ℕ) • x = 0) :
    Injective (fun x : B => r • x) := by
  obtain ⟨n,h⟩ := exp
  intro x y he
  change r • x = r • y at he
  have hd : addOrderOf (x-y) ∣ Nat.gcd (2^n) r :=
    Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (h _))
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [nsmul_sub,he,sub_self]))
  rw [((Nat.coprime_two_left.mpr hr).pow_left n)] at hd
  have hz : (1 : ℕ) • (x-y) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
  rwa [one_smul,sub_eq_zero] at hz

/-- The same order comparison transfers to class groups, making the norm injective. -/
theorem class_transfer [Fintype A] [Fintype A₀] [Fintype B] [Fintype B₀]
    (hr : Odd r)
    (index : Fintype.card B * Fintype.card A₀ ≤ Fintype.card A * Fintype.card B₀)
    (i : A₀ →+ A) (onto : Surjective i)
    (j : B₀ →+ B) (N : B →+ B₀)
    (exp : ∃ n : ℕ, ∀ x : B₀, (2^n : ℕ) • x = 0)
    (norm : ∀ x, N (j x) = r • x) : Injective N := by
  have le : Fintype.card B ≤ Fintype.card B₀ := by
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := A₀))
    exact index.trans ((Nat.mul_le_mul_right _ (Fintype.card_le_of_surjective i onto)).trans_eq
      (Nat.mul_comm _ _))
  have ontoN : Surjective N := by
    intro y
    obtain ⟨x,hx⟩ := Finite.surjective_of_injective (odd_injective hr exp) y
    exact ⟨j x, (norm x).trans hx⟩
  exact ((Fintype.bijective_iff_surjective_and_card N).mpr
    ⟨ontoN, le_antisymm le (Fintype.card_le_of_surjective _ ontoN)⟩).1

/-- Eliminate a hidden class. The class map is invariant after norm, hence
kills moving differences by injectivity of that norm. -/
theorem moving_unit (hr : Odd r) (σ : V →+ V) (τ : U →+ U)
    (per : ∀ x, σ^[r] x=x) (two : ∀ v : V, v+v=0)
    (inc : U →+ V) (equiv : ∀ x, σ (inc x) = inc (τ x))
    (cl : V →+ B) (N : B →+ B₀) (inj : Injective N)
    (invariant : ∀ v, N (cl (σ v)) = N (cl v))
    (ker : ∀ v, cl v=0 → ∃ u, inc u=v)
    (v : V) (moving : orbit σ r v = 0) :
    ∃ u, inc (u - τ u) = v := by
  obtain ⟨x,hx⟩ := (moving_iff hr σ per two v).mp moving
  have hz : cl v=0 := by
    rw [← hx, map_sub, sub_eq_zero]
    exact inj (invariant x).symm
  obtain ⟨y,hy⟩ := ker _ hz
  have he (i : ℕ) : inc (τ^[i] y) = σ^[i] v := by
    induction i with
    | zero => exact hy
    | succ i ih => rw [iterate_succ_apply', ← equiv, ih, iterate_succ_apply']
  have hN : inc (orbit τ r y) = 0 := by
    rw [orbit_def,map_sum]
    simpa only [he] using (show (∑ i ∈ range r, σ^[i] v) = 0 from moving)
  obtain ⟨w,hw⟩ := weighted τ y r
  exact ⟨w,by rw [← hw,map_sub,hN,sub_zero,map_nsmul,hy,odd_scalar hr v (two v)]⟩

end FirstPrimes.OddOrbit
