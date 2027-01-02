import Signs33

namespace Granville.Free34
open Finset Signs33

/-- A norm-square element y with partner z is a rational square class.
Use the opposite sign of m if y+m is zero. -/
theorem normClass {K : Type*} [CommRing K] {y z m : K} (h : y*z = m^2) :
    (y+m)^2 = y*(y+z+2*m) := by
  linear_combination -h

/-- When the half-product swaps with its complement, the new analytic
branch has value t/x. The arithmetic root changes to b*m/v. -/
theorem freeze {K : Type*} [Field K] {x v t m b : K}
    (hx : x ≠ 0) (ht : t ≠ 0) (hv : v ≠ 0)
    (h : m = b*t) (hb : b^2=1) (same : v^2=x^2) :
    (b*m/v)/(t/x) = v/x := by
  rw [h]
  field_simp
  rw [hb,same]
  ring

/-- Weighted bias within one full-product sign.
p and q are the sign masses in the chosen branch, r and s outside. -/
theorem conditionalBias {p q r s δ : ℝ}
    (allRows : |(p-q)+(r-s)| ≤ δ)
    (complement : |(p-q)-(r-s)| ≤ δ) : |p-q| ≤ δ := by
  obtain ⟨a,b⟩ := abs_le.mp allRows
  obtain ⟨c,d⟩ := abs_le.mp complement
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Neither sign branch can be contained in a single affine hyperplane
if every nontrivial character has bias at most 1/4. -/
theorem spread {p q other : ℝ} (total : (p+q)+other=1)
    (full : |p+q-other| ≤ 1/4) (row : |p-q| ≤ 1/4) :
    1/16 ≤ p ∧ 1/16 ≤ q := by
  obtain ⟨a,b⟩ := abs_le.mp full
  obtain ⟨c,d⟩ := abs_le.mp row
  constructor <;> linarith

/-- On a branch of total mass T, enough precision forces full coverage,
provided each place contributes at most one pattern. -/
theorem allPlaces {ι α β : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (χ : ι → α → ℝ) (w : α → ℝ)
    (o : ι) {E : ℝ}
    (ortho : ∀ a b, ∑ i, χ i a * χ i b =
      if a=b then (Fintype.card ι : ℝ) else 0)
    (ones : ∀ a, χ o a = 1)
    (unit : ∀ i a, |χ i a| = 1)
    (bounds : ∀ i, i≠o → |bias χ w i| ≤ E)
    (gap : ((Fintype.card ι : ℝ)-1)*E < ∑ b, w b)
    (T : Finset β) (f : β → α) (seen : ∀ a, w a ≠ 0 → ∃ b ∈ T, a=f b) :
    Fintype.card α ≤ T.card := by
  have ht : (univ : Finset α) ⊆ T.image f := by
    intro a _
    have h := missing χ w o ortho ones unit bounds a gap
    obtain ⟨b,hb,e⟩ := seen a h
    exact mem_image.mpr ⟨b,hb,e.symm⟩
  rw [← card_univ]
  exact (card_le_card ht).trans card_image_le

#print axioms normClass
#print axioms freeze
#print axioms conditionalBias
#print axioms spread
#print axioms allPlaces
end Granville.Free34
