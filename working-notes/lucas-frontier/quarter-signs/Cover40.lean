import LucasEndpoint
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Conditional implications for the degree-30 spectral argument. No spectral
inequality or cyclotomic field degree formula is asserted here. -/
namespace Granville.Cover40

/-- Two discarded labels agree as soon as the indicated roots of unity
in the auxiliary field have order dividing 60. -/
theorem sameLabel {G : Type*} [CommGroup G] {d : ℕ} (hd : Odd d)
    {z w : G} (he : (z^30)^d = (w^30)^d)
    (hμ : ∀ t : G, t^(30*d) = 1 → t^60 = 1) :
    z^30 = w^30 := by
  have hh : (z^30/w^30)^d = 1 := by
    rw [div_pow, he, div_eq_one]
  have he' : (z/w)^(30*d) = 1 := by
    rw [pow_mul,div_pow]
    exact hh
  have hh' : (z^30/w^30)^2 = 1 := by
    rw [← div_pow, ← pow_mul]
    exact hμ _ he'
  obtain ⟨j,hj⟩ := hd
  rw [hj, pow_succ, pow_mul, hh', one_pow, one_mul] at hh
  exact div_eq_one.mp hh

/-- Degree 30, band endpoint 19/10. Repeated even valuations have gain
18/19 per unit at depth two, and at least sqrt(5)-20/19 at depth four. -/
theorem retainedCost {C D y L h A K : ℝ}
    (hc : 0 ≤ D) (hy : 0 ≤ y) (hl : 0 ≤ L) (hh : 0 ≤ h)
    (hK : (2738/285)*A ≤ (18/19)*K)
    (hprice : (18/19)*(C-D) + (Real.sqrt 5 - 20/19)*D ≤
        (2738/285)*(y/15 + 2*L + h + A)) :
    C + 0.249*D ≤ 0.6761*y + 20.3*L + 10.15*h + K := by
  have hs : (2.236 : ℝ) ≤ Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  linarith [mul_le_mul_of_nonneg_right hs hc]

/-- Sharp positive margin on the retained part before paying the remaining
arithmetic costs. D is the portion of C occurring with multiplicity at least 4. -/
theorem evenGap {M C D H E B : ℝ} (hh : 0 < H)
    (hm : 14*H ≤ 15*M)
    (hc : C + 0.249*D ≤ 0.6761*M + E)
    (he : M ≤ C+B) :
    0.302*H + 0.249*D < B+E := by linarith

theorem prices :
    (2738/285:ℝ)*10.269 ≤ 18/19*110 ∧
    (2738/285:ℝ)*13.564 ≤ 18/19*143 ∧
    (2738/285:ℝ)*15.097 ≤ 18/19*159 ∧
    (2738/285:ℝ)*18.393 ≤ 18/19*192 := by norm_num
#print axioms prices
#print axioms sameLabel
#print axioms retainedCost
#print axioms evenGap
end Granville.Cover40
