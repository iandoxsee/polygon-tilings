import CollapseHeight

namespace Granville.Projected
open Finset

/-- Separate the exact orders once the circular index and the ordinary
    class number agree on every odd-index fixed field. -/
theorem exactOrders (w : ℕ) (U C : ℕ → ℕ)
    (fixed : ∀ m, m ∣ w →
      (∑ n ∈ Nat.divisors m, U n) = ∑ n ∈ Nat.divisors m, C n)
    (m : ℕ) (pos : 0 < m) (hm : m ∣ w) : U m = C m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hmem : m ∈ Nat.divisors m := Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
    have h := fixed m hm
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ C hmem] at h
    have same : (∑ i ∈ (Nat.divisors m).erase m, U i) =
        ∑ i ∈ (Nat.divisors m).erase m, C i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      obtain ⟨hne,hdiv⟩ := Finset.mem_erase.mp hi
      have div := (Nat.mem_divisors.mp hdiv).1
      exact ih i (lt_of_le_of_ne (Nat.le_of_dvd pos div) hne)
        (Nat.pos_of_dvd_of_pos div pos) (dvd_trans div hm)
    omega

/-- The sparse multiple of the annihilator makes each block square
    after division by the same scalar and a square. The pair product
    suffices even when some blocks vanish on reduction. -/
theorem blockSigns {A F ι : Type} [CommRing A] [Field F] (red : A →+* F)
    (v : ι → A) (scalar : A) (root : ι → A)
    (rep : ∀ i, v i = scalar * (root i)^2)
    (chi : F → ℤ) (mul : ∀ x y, chi (x*y) = chi x * chi y)
    (sgn : ∀ x, x ≠ 0 → chi x = 1 ∨ chi x = -1) :
    ∀ i j, red (v i) ≠ 0 → red (v j) ≠ 0 → chi (red (v i)) = chi (red (v j)) := by
  apply collapseSigns red v _ chi mul sgn
  intro i j
  refine ⟨scalar * root i * root j, ?_⟩
  rw [rep i, rep j]
  ring

#print axioms exactOrders
#print axioms blockSigns
end Granville.Projected
