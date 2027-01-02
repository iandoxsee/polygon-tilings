import Projective30

namespace Granville.Digit30
open Audit28 Audit27 LayerPrimitive OldBound Finset ExceptionAudit Permutation29
variable {P Q S : ℤ} {n p : ℕ} {f h : ℕ → ℤ}

/-- The signed last factor itself preserves every p-adic distance,
including precision far beyond the divisibility of the starting value. -/
theorem layer_distance (hp : Admissible P Q) (hn : 12<n) (pr : Nat.Prime p)
    (hit : p ∣ payload P Q n) (s : Signed P Q f) (t : Signed P S h)
    (sm : (p:ℤ) ∣ S-Q) (k : ℕ) :
    (p:ℤ)^k ∣ h n - f n ↔ (p:ℤ)^k ∣ S-Q := by
  obtain ⟨off,np,_,law⟩ := prime_data hp hn (Nat.prime_def.mp pr) hit
  exact raw_layer hn pr off np law s t sm k

/-- One primitive prime, even just modulo p, distinguishes all roots
with the same signed last factor and the same first coefficient. -/
theorem rigidity (hp : Admissible P Q) (hn : 12<n) (pr : Nat.Prime p)
    (hit : p ∣ payload P Q n) (s : Signed P Q f) (t : Signed P S h)
    (sm : (p:ℤ) ∣ S-Q) (same : h n = f n) : S = Q := by
  by_contra ne
  let k := (S-Q).natAbs
  have d := (layer_distance hp hn pr hit s t sm k).mp (by rw [same,sub_self];simp)
  have lo : p^k ≤ k := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)) (intpow.mpr d)
  exact (Nat.lt_two_pow_self (n:=k)).not_ge
    ((Nat.pow_le_pow_left pr.two_le k).trans lo)

#print axioms layer_distance
#print axioms rigidity
end Granville.Digit30
