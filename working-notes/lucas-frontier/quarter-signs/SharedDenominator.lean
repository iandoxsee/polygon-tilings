import DyadicLift

namespace Granville.SharedDenominator

/-- Multiplicity at a primitive root of order d in the Fejér product. -/
def weight (L d : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (L / d), (L - (j+1)*d)

theorem weight_lower (L d q : ℕ) (hd : 0 < d) (hq : 2*(q*d) ≤ L) :
    q * (L / 2) ≤ weight L d := by
  have hsub : q ≤ L / d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  calc
    _ = ∑ _j ∈ Finset.range q, L / 2 := by simp
    _ ≤ ∑ j ∈ Finset.range q, (L - (j+1)*d) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have hmul := Nat.mul_le_mul_right d (show j+1 ≤ q from Finset.mem_range.mp hj)
      omega
    _ ≤ weight L d := Finset.sum_le_sum_of_subset (Finset.range_mono hsub)

/-- Total truncation allows one denominator, even when several indices
    have the same pole at a given root of unity. -/
theorem enough_copies {ι : Type*} (I : Finset ι) (j k : ι → ℕ)
    (L d q h M : ℕ) (hd : 0 < d) (hq : 2*(q*d) ≤ L)
    (hh : 8*M ≤ h * (q * (L / 2)))
    (hM : ∑ i ∈ I, (j i + k i) ≤ M) :
    ∑ i ∈ I, 4*(2*j i + k i) ≤ h * weight L d := by
  calc
    _ ≤ ∑ i ∈ I, 8*(j i + k i) := Finset.sum_le_sum fun i _ => by omega
    _ = 8 * ∑ i ∈ I, (j i + k i) := (Finset.mul_sum ..).symm
    _ ≤ 8*M := Nat.mul_le_mul_left 8 hM
    _ ≤ _ := hh.trans (Nat.mul_le_mul_left h (weight_lower L d q hd hq))

/-- The chosen closed-form parameters. q is always even in the application. -/
theorem parameters (t q h d : ℕ) (hd : 0 < d) (ht : d ≤ 12*t) (he : Even q) :
    let L := 24*t*q
    let M := h*(3*t*q^2/2)
    8*M ≤ h*weight L d ∧
    h*(L^3-L)/3 + 6*t*(t+1) ≤ 3072*M*t^2*q + 6*t*(t+1) := by
  obtain ⟨k, rfl⟩ := he
  dsimp only
  let L := 24*t*(k+k)
  have hl : L / 2 = 12*t*(k+k) := by
    have : L = 2*(12*t*(k+k)) := by dsimp [L]; ring
    omega
  have hm : 3*t*(k+k)^2/2 = 6*t*k^2 := by
    have : 3*t*(k+k)^2 = 2*(6*t*k^2) := by ring
    omega
  rw [hm]
  constructor
  · have hq : 2*((k+k)*d) ≤ L := calc
      _ ≤ 2*((k+k)*(12*t)) := by gcongr
      _ = L := by dsimp [L]; ring
    have w := Nat.mul_le_mul_left h (weight_lower L d (k+k) hd hq)
    rw [hl] at w
    apply le_trans _ w
    exact le_of_eq (by ring)
  · apply Nat.add_le_add_right
    have hc : h*(L^3-L) ≤ h*L^3 := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    have hx : h*L^3 = 3*(3072*(h*(6*t*k^2))*t^2*(k+k)) := by dsimp [L]; ring
    change h*(L^3-L)/3 ≤ _
    omega

/-- Equal residue signs give a canonically signed product in odd characteristic. -/
theorem odd_branch {R : Type*} [CommRing R] {x y : R}
    (sign : x^2 = 1) (frob : y = x) : x*y = 1 := by
  rw [frob, ← pow_two, sign]

#print axioms enough_copies
#print axioms parameters
#print axioms odd_branch
end Granville.SharedDenominator
