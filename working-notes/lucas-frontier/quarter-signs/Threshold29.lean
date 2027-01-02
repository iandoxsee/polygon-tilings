import GeometryPair29

namespace Granville.Geometry29
open Finset

variable {m k H n : ℕ} {allowed : ℕ → Prop}

private lemma chooseDen (dense : Dense H allowed) (kp : 0 < k)
    (room : H*k*(k+1) ≤ m) (large : m ≤ 64*H*k^2) :
    ∃ D, allowed D ∧ m/D = k ∧ D^2 ≤ 64*(m*H) := by
  obtain ⟨d,lo,hi,ok⟩ := dense (m/(k+1))
  have dp : 0 < d := lt_of_le_of_lt (Nat.zero_le _) lo
  have low : m < d*(k+1) := (Nat.div_lt_iff_lt_mul (by omega)).mp lo
  have high : d*k ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<k+1 by omega)
    have a := Nat.mul_le_mul_right k (Nat.div_mul_le_self m (k+1))
    have b := Nat.mul_le_mul_right (k*(k+1)) hi
    nlinarith only [a,b,room]
  refine ⟨d,ok,le_antisymm ?_ ?_,?_⟩
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul dp).mpr (by nlinarith))
  · exact (Nat.le_div_iff_mul_le dp).mpr (by nlinarith)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos kp 2)
  nlinarith only [Nat.mul_le_mul high high,Nat.mul_le_mul_left m large]

/-- Two bounded denominators always exist in the large-offset regime.
The sign-switch condition and the two density hypotheses are inputs. -/
theorem thresholds (eligible : ℕ → Prop) [DecidablePred eligible]
    (den : Dense H allowed) (lab : Dense H eligible) (hp : 0 < H)
    (linearBound : n ≤ H*m^2)
    (switch : ∀ d, allowed d → H*m*d < n →
      ((range (m/d+1)).filter eligible).card % 2 = 0) :
    n < 4096*H^7 ∨ n^2 ≤ 64*(H*m)^3 := by
  by_cases sm : m < 64*H^3
  · left
    have a := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left sm (show 2 ≠ 0 by decide)) hp
    nlinarith only [a,linearBound]
  right
  let R := Nat.sqrt (m/H)
  have lb : 8*H ≤ R := by
    have u : (8*H)^2 ≤ m/H := (Nat.le_div_iff_mul_le hp).mpr (by nlinarith)
    exact Nat.le_sqrt.mpr (by simpa only [sq] using u)
  have a : R^2*H ≤ m := (Nat.le_div_iff_mul_le hp).mp (Nat.sqrt_le' _)
  have b : m < (R+1)^2*H :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_sqrt' _)
  obtain ⟨k,ki,kj,ok⟩ := lab (R/4)
  have kp : 2 ≤ k := by omega
  have room : H*k*(k+1) ≤ m := by
    have z := Nat.mul_le_mul (show k ≤ R by omega) (show k+1 ≤ R by omega)
    nlinarith only [a,Nat.mul_le_mul_left H z]
  have large : m ≤ 64*H*(k-1)^2 := by
    have z := Nat.pow_le_pow_left (show R+1 ≤ 8*(k-1) by omega) 2
    nlinarith only [b,Nat.mul_le_mul_left H z]
  obtain ⟨D,dh,dk,db⟩ := chooseDen den (show 0<k by omega) room
    ((le_trans large) (Nat.mul_le_mul_left (64*H) (Nat.pow_le_pow_left (by omega) 2)))
  have room' : H*(k-1)*(k-1+1) ≤ m :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left H (Nat.sub_le k 1)) (by omega)) room
  obtain ⟨E,eh,ek,eb⟩ := chooseDen den (show 0<k-1 by omega) room' large
  exact adjacent eligible allowed switch ok dh eh dk (by omega) db eb

#print axioms thresholds
end Granville.Geometry29
