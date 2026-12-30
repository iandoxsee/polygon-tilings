import Correction
import Mathlib.Data.Nat.ModEq

/-! Computing each correction term by one negative inverse.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
open Finset
variable {K : Type*} [Field K] {h a : ℕ}

lemma solved {r : ℕ} (s : h ∣ 1+a*r) : h.Coprime a := by
  have hm : h.gcd a ∣ 1+a*r := (Nat.gcd_dvd_left _ _).trans s
  have hp : h.gcd a ∣ a*r := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have hc := Nat.dvd_sub hm hp
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one (by simpa using hc))

theorem finiteInverse (hh : 0 < h) (hc : h.Coprime a) :
    ∃ r : ℕ, r < h ∧ h ∣ 1+a*r := by
  obtain ⟨z,ha,hz⟩ := Nat.chineseRemainder hc.symm 0 (h-1)
  have dd : a ∣ z := Nat.modEq_zero_iff_dvd.mp ha
  obtain ⟨q,rfl⟩ := dd
  refine ⟨q % h, Nat.mod_lt _ hh, Nat.modEq_zero_iff_dvd.mp ?_⟩
  have hm : a*(q%h) ≡ h-1 [MOD h] := ((Nat.mod_modEq q h).mul_left a).trans hz
  have hn := hm.add_left 1
  rw [Nat.add_sub_of_le hh] at hn
  exact hn.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl h))

theorem inverseTerm (K : Type*) [Field K] {r : ℕ} (hr : r < h) (s : h ∣ 1+a*r) :
    oneTerm K h a = W K h r := by
  unfold oneTerm
  rw [sum_eq_single_of_mem r (mem_range.mpr hr), if_pos s]
  intro x hx ne
  refine if_neg ?_
  intro ht
  have hm := (Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr s).symm
  have hu : x ≡ r [MOD h] :=
    Nat.ModEq.cancel_left_of_coprime (solved s) (Nat.ModEq.add_left_cancel' 1 hm)
  exact ne (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hx), Nat.mod_eq_of_lt hr] using hu)

theorem nonunitTerm (K : Type*) [Field K] (hc : ¬h.Coprime a) : oneTerm K h a = 0 := by
  exact sum_eq_zero (fun _ _ => if_neg (fun ht => hc (solved ht)))

end FirstPrimes.Spacing
