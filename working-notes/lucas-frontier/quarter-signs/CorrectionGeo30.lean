import Threshold29
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

namespace Granville.Geometry30
open Geometry29 Finset

/-- Allowed multipliers in a fixed progression. -/
def permissible (n b r : ℕ) : Prop :=
  0 < r ∧ r ≡ 1 [MOD b] ∧ r.Coprime n

variable {M b l e n m H L : ℕ}

/-- Any permitted multiplier can be tested below twice the correction
period while retaining coprimality, including with the removed prime. -/
theorem short (pb : 0<b) (pm : 0<M) (pr : Nat.Prime l) (pe : 0<e)
    (idx : n = M*l^e) {r : ℕ} (ok : permissible n b r) :
    ∃ s, permissible n b s ∧ s ≤ 2*(b*M) ∧ s ≡ r [MOD b*M] := by
  obtain ⟨rp,rb,rc⟩ := ok
  rw [idx,Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff pe] at rc
  have off : ¬ l ∣ r := pr.coprime_iff_not_dvd.mp rc.2.symm
  let a := (r-1) % (b*M) + 1
  have sa : a ≡ r [MOD b*M] := by
    have h := (Nat.mod_modEq (r-1) (b*M)).add_right 1
    rwa [Nat.sub_add_cancel rp] at h
  have pa : 0 < a := by unfold a; omega
  have la : a ≤ b*M := Nat.mod_lt _ (Nat.mul_pos pb pm)
  have aux (s : ℕ) (ps : 0<s) (hs : s ≡ r [MOD b*M]) (ns : ¬ l ∣ s) :
      permissible n b s := by
    refine ⟨ps,(hs.of_dvd (dvd_mul_right b M)).trans rb,?_⟩
    rw [idx,Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff pe]
    refine ⟨?_,(pr.coprime_iff_not_dvd.mpr ns).symm⟩
    apply Nat.coprime_of_dvd'
    intro p pp d dp
    rw [← rc.1.gcd_eq_one]
    exact Nat.dvd_gcd ((hs.dvd_iff (dvd_mul_of_dvd_right dp _)).mp d) dp
  by_cases h : l ∣ a
  · have hs : b*M+a ≡ r [MOD b*M] := by
      have h' : b*M*1+a ≡ a [MOD b*M] := Nat.ModEq.modulus_mul_add
      rw [mul_one] at h'
      exact h'.trans sa
    have ns : ¬ l ∣ b*M+a := fun hit => off ((sa.dvd_iff ((Nat.dvd_add_left h).mp hit)).mp h)
    exact ⟨_,aux _ (by omega) hs ns,by omega,hs⟩
  exact ⟨a,aux a pa sa h,by omega,sa⟩

/-- Dichotomy used after the character estimate. For short periods the
local sign is periodic; for long ones a negative sign occurs early. -/
theorem angular (pb : 0<b) (pm : 0<M) (pr : Nat.Prime l) (pe : 0<e)
    (idx : n = M*l^e) (eligible allowed sign : ℕ → Prop) [DecidablePred eligible]
    (den : Dense H allowed) (lab : Dense H eligible) (hp : 0<H)
    (nozero : ∀ r, permissible n b r → r*m < n → sign r)
    (periodic : ∀ r s, permissible n b r → permissible n b s →
      s ≡ r [MOD b*M] → sign s → sign r)
    (cancel : L < 2*(b*M) → ∃ r, permissible n b r ∧ r ≤ L ∧ ¬sign r)
    (linear : (∀ r, permissible n b r → sign r) → n ≤ H*m^2)
    (switch : (∀ r, permissible n b r → sign r) →
      ∀ d, allowed d → H*m*d < n →
      ((range (m/d+1)).filter eligible).card % 2 = 0) :
    n ≤ L*m ∨ n < 4096*H^7 ∨ n^2 ≤ 64*(H*m)^3 := by
  by_cases hi : n ≤ L*m
  · exact Or.inl hi
  have neg (r : ℕ) (ok : permissible n b r) (le : r ≤ L) : sign r :=
    nozero r ok ((Nat.mul_le_mul_right m le).trans_lt (Nat.lt_of_not_ge hi))
  have small : 2*(b*M) ≤ L := by
    by_contra! h
    obtain ⟨r,ok,le,no⟩ := cancel h
    exact no (neg r ok le)
  have allr (r : ℕ) (hr : permissible n b r) : sign r := by
    obtain ⟨s,ok,le,eq⟩ := short pb pm pr pe idx hr
    exact periodic r s hr ok eq (neg s ok (le.trans small))
  exact Or.inr (thresholds eligible den lab hp (linear allr) (switch allr))
#print axioms short
#print axioms angular
end Granville.Geometry30
