import PairedSpacing
import GridFold

/-! The repeated-factor projection for both actual sign bits and correction.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
open Finset
variable {d p N : ℕ}

def entry (K : Type*) [Field K] (N a j : ℕ) : K :=
  if N.Coprime j then W K N (a*j%N) else 0

def F (K : Type*) [Field K] (N k a : ℕ) := gridSum (entry K N a) k

theorem entryPeriod (K : Type*) [Field K] (d a i : ℕ) :
    entry K d a i = entry K d a (i%d) := by
  have hc : d.Coprime i ↔ d.Coprime (i%d) := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec d i,Nat.gcd_comm (i%d)]
  simp only [entry,hc,Nat.mul_mod_mod]

theorem entryMirror (K : Type*) [Field K] (hd : 0 < d) (a i : ℕ) (hi : i ≤ d) :
    entry K d a i = entry K d a (d-i) := by
  have hc : d.Coprime i ↔ d.Coprime (d-i) := by
    unfold Nat.Coprime
    have hg := Nat.gcd_sub_self_right (show d-i ≤ d by omega)
    rw [show d-(d-i) = i by omega] at hg
    rw [Nat.gcd_comm (d-i) i, Nat.gcd_comm (d-i) d] at hg
    rw [← hg, Nat.gcd_sub_self_right hi, Nat.gcd_comm]
  have ht := Nat.mod_lt (a*i) hd
  have hu := Nat.mod_lt (a*(d-i)) hd
  have he : (a*i%d+a*(d-i)%d)%d=0 := by
    rw [Nat.add_mod_mod,Nat.mod_add_mod,← Nat.mul_add,Nat.add_sub_of_le hi]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)
  have eq : W K d (a*i%d) = W K d (a*(d-i)%d) := by
    unfold W
    congr 1
    by_cases h : a*i%d+a*(d-i)%d < d
    · rw [Nat.mod_eq_of_lt h] at he
      omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at he
      omega
  simp only [entry,hc,eq]

theorem weightedFold (K : Type*) [Field K] [CharP K 2] (ho : Odd d) (a k : ℕ) :
    F K d k a = F K d (foldCut d k) a := by
  apply prefixFold ho _ _ (entryPeriod K d a) (entryMirror K ho.pos a)
  simp [entry,W]

theorem scaleW (K : Type*) [Field K] [CharP K 2] (ho : Odd p) (d x : ℕ) :
    W K (p*d) (p*x%(p*d)) = W K d (x%d) := by
  have hp : (p:K) = 1 := by
    obtain ⟨t,rfl⟩ := ho
    simp [two_mul, CharTwo.add_self_eq_zero]
  have hm (u v : ℕ) : min (p*u) (p*v) = p*min u v := by
    rcases le_total u v with h|h
    · rw [min_eq_left h,min_eq_left (Nat.mul_le_mul_left p h)]
    · rw [min_eq_right h,min_eq_right (Nat.mul_le_mul_left p h)]
  unfold W
  rw [Nat.mul_mod_mul_left,← Nat.mul_sub,hm,Nat.cast_mul,hp,one_mul]

theorem projectF (K : Type*) [Field K] [CharP K 2] (ho : Odd N)
    (sq : p^2 ∣ N) (a k : ℕ) :
    F K N k (p*a) = F K (N/p) (foldCut (N/p) k) a := by
  have h1 : p ∣ N := (dvd_pow_self p (by decide : 2 ≠ 0)).trans sq
  have hd := (Nat.dvd_div_iff_mul_dvd h1).mpr (show p*p ∣ N by simpa [pow_two] using sq)
  have hc := (Nat.coprime_two_left.mpr ho).symm
  have po := Nat.coprime_two_left.mp (hc.of_dvd_left h1).symm
  have do' := Nat.coprime_two_left.mp (hc.of_dvd_left (Nat.div_dvd_of_dvd h1)).symm
  rw [← weightedFold K do' a k]
  unfold F gridSum
  refine sum_congr rfl ?_
  intro j _
  have hm (y : ℕ) : N.Coprime y ↔ (N/p).Coprime y := by
    conv_lhs => rw [← Nat.mul_div_cancel' h1]
    rw [Nat.coprime_mul_iff_left]
    exact ⟨And.right,fun h => ⟨h.of_dvd_left hd,h⟩⟩
  have hs := scaleW K po (N/p) (a*(j+1))
  rw [Nat.mul_div_cancel' h1] at hs
  simp only [entry,hm, mul_assoc,hs]

theorem projectD (K : Type*) [Field K] (prime : p.Prime)
    (sq : p^2 ∣ N) (u : ℕ → ℕ → ℕ) (a : ℕ) :
    D K N u (p*a) = 0 := by
  unfold D
  apply sum_eq_zero
  intro h hh
  refine if_neg ?_
  rintro ⟨_, cop, sf⟩
  have hph := (Nat.coprime_mul_iff_right.mp cop).1.symm
  have ht := (prime.coprime_iff_not_dvd.mpr (prime.coprime_iff_not_dvd.mp hph)).pow_left 2
  have hv : p^2 ∣ h*(N/h) := by rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hh).1]; exact sq
  have hx := ht.dvd_of_dvd_mul_left hv
  rw [pow_two] at hx
  exact (Nat.prime_iff.mp prime).not_unit (sf p hx)

end FirstPrimes.Spacing
