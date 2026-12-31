import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Field.Equiv
import Mathlib.Algebra.Ring.Aut
import Mathlib.Data.Nat.Prime.Basic

/-! A fixed power can have a fixed root.

Let σ be central and act by the exponent a on the mth roots of unity.
For b ≠ 0 with fixed mth power, write r(τ) = τ(b)/b. Commuting τ and σ
gives τ(r(σ))/r(σ) = r(τ)^(a−1). Raise r(σ) to a Bézout inverse of
a−1 modulo m. This produces a root of unity u such that b/u is fixed.

This works for arbitrary m, with no assumption that the field contains
a primitive mth root. Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.KummerDescent

variable {L : Type*} [Field L] {m : ℕ} {a : ℤ} {b : L}

/-- Invert an exponent on the mth roots contained in L. -/
theorem undo_power {z : L} (hz : z ≠ 0) (root : z^m = 1) (cop : Int.gcd a m = 1) :
    (z^a)^Int.gcdA a m = z := by
  have he := Int.gcd_eq_gcd_ab a m
  rw [cop, Int.natCast_one] at he
  calc
    _ = z^(a * Int.gcdA a m + (m:ℤ) * Int.gcdB a m) := by
      rw [zpow_add₀ hz,zpow_mul,zpow_mul,zpow_natCast,root,one_zpow,mul_one]
    _ = z := by rw [← he,zpow_one]

theorem ratio_root {τ : RingAut L} (hb : b ≠ 0) (fixed : τ (b^m) = b^m) :
    (τ b / b)^m = 1 := by
  rw [div_pow,← map_pow,fixed,div_self (pow_ne_zero _ hb)]

/-- It suffices for σ and τ to commute on b. -/
theorem ratio_action {σ τ : RingAut L} (hb : b ≠ 0)
    (comm : τ (σ b) = σ (τ b)) (fixed : τ (b^m) = b^m)
    (act : ∀ z : L, z^m = 1 → σ z = z^a) :
    τ (σ b / b) / (σ b / b) = (τ b / b)^(a-1) := by
  have hn := div_ne_zero ((map_ne_zero τ).mpr hb) hb
  rw [map_div₀,comm,div_div_div_comm,← map_div₀,
    act _ (ratio_root hb fixed),zpow_sub₀ hn,zpow_one]

/-- The same correcting root of unity works for every τ commuting with σ. -/
theorem correction {σ : RingAut L} (hb : b ≠ 0) (fixed : σ (b^m) = b^m)
    (act : ∀ z : L, z^m = 1 → σ z = z^a) (cop : Int.gcd (a-1) m = 1) :
    ∃ ζ : L, ζ^m = 1 ∧ (b*ζ)^m = b^m ∧
      ∀ τ : RingAut L, τ (σ b) = σ (τ b) → τ (b^m) = b^m → τ (b*ζ) = b*ζ := by
  let s := σ b / b
  let e := Int.gcdA (a-1) m
  let u := s^e
  have hs : s^m = 1 := ratio_root hb fixed
  have hn : u ≠ 0 := zpow_ne_zero _ (div_ne_zero ((map_ne_zero σ).mpr hb) hb)
  have hu : u^m = 1 := by
    unfold u
    rw [← zpow_natCast,← zpow_mul,mul_comm e,zpow_mul,zpow_natCast,hs,one_zpow]
  refine ⟨u⁻¹,by rw [inv_pow,hu,inv_one],by rw [mul_pow,inv_pow,hu,inv_one,mul_one],?_⟩
  intro τ comm ft
  have hr := div_ne_zero ((map_ne_zero τ).mpr hb) hb
  have he : τ u / u = τ b / b := by
    unfold u s e
    rw [map_zpow₀,← div_zpow,ratio_action hb comm ft act]
    exact undo_power hr (ratio_root hb ft) cop
  rw [← div_eq_mul_inv, map_div₀]
  apply (div_eq_one_iff_eq (div_ne_zero hb hn)).mp
  rw [div_div_div_comm,he,div_self hr]

variable {G : Type*} [Group G] (ρ : G →* RingAut L)

/-- Centrality suffices. No finiteness or abelian hypothesis on G is needed. -/
theorem descend_central (σ : G) (central : ∀ τ : G, τ*σ = σ*τ)
    (fixed : ∀ τ : G, ρ τ (b^m) = b^m)
    (act : ∀ z : L, z^m = 1 → ρ σ z = z^a) (cop : Int.gcd (a-1) m = 1) :
    ∃ ζ : L, ζ^m = 1 ∧ (b*ζ)^m = b^m ∧ ∀ τ : G, ρ τ (b*ζ) = b*ζ := by
  by_cases hb : b = 0
  · exact ⟨1,one_pow _,by rw [mul_one],fun τ => by rw [hb,zero_mul,map_zero]⟩
  obtain ⟨ζ,root,power,desc⟩ := correction hb (fixed σ) act cop
  refine ⟨ζ,root,power,fun τ => desc (ρ τ) ?_ (fixed τ)⟩
  change (ρ τ * ρ σ) b = (ρ σ * ρ τ) b
  rw [← map_mul,← map_mul,central]

variable {H : Type*} [CommGroup H] (φ : H →* RingAut L)

/-- The prime-power case needs only a nontrivial action modulo ℓ. -/
theorem descend_prime_power (σ : H) {ℓ j : ℕ} (prime : ℓ.Prime)
    (fixed : ∀ τ : H, φ τ (b^(ℓ^j)) = b^(ℓ^j))
    (act : ∀ z : L, z^(ℓ^j) = 1 → φ σ z = z^a) (nontriv : ¬ (ℓ:ℤ) ∣ a-1) :
    ∃ ζ : L, ζ^(ℓ^j) = 1 ∧ (b*ζ)^(ℓ^j) = b^(ℓ^j) ∧ ∀ τ : H, φ τ (b*ζ) = b*ζ := by
  apply descend_central φ σ (fun τ => mul_comm τ σ) fixed act
  rw [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast]
  have cop := prime.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr nontriv)
  exact (cop.symm.pow_right j).gcd_eq_one

/-- Finite Galois form. A base-field element gains no new mth power
representation in the extension under the stated central action. -/
theorem power_iff {F : Type*} [Field F] [Algebra F L] [FiniteDimensional F L]
    [IsGalois F L] (σ : L ≃ₐ[F] L) (central : ∀ τ : L ≃ₐ[F] L, τ*σ = σ*τ)
    (act : ∀ z : L, z^m = 1 → σ z = z^a) (cop : Int.gcd (a-1) m = 1) (x : F) :
    (∃ b : L, b^m = algebraMap F L x) ↔ ∃ c : F, c^m = x := by
  constructor
  · rintro ⟨y,hy⟩
    let ψ : (L ≃ₐ[F] L) →* RingAut L :=
      { toFun := fun τ => τ.toRingEquiv
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have fixed : ∀ τ, ψ τ (y^m) = y^m := by
      intro τ
      rw [hy]
      exact τ.commutes x
    obtain ⟨ζ,_,he,hf⟩ := descend_central ψ σ central fixed act cop
    obtain ⟨c,hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=F) (y*ζ)).mpr hf
    refine ⟨c,(algebraMap F L).injective ?_⟩
    rw [map_pow,hc,he,hy]
  · rintro ⟨c,hc⟩
    exact ⟨algebraMap F L c,by rw [← map_pow,hc]⟩

#print axioms power_iff
#print axioms undo_power
#print axioms ratio_action
#print axioms correction
#print axioms descend_central
#print axioms descend_prime_power

end FirstPrimes.KummerDescent
