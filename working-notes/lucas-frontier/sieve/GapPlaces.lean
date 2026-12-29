import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Logarithmic place contributions in bits, normalized by the field degree. -/
noncomputable section
open NumberField Finset
open scoped Classical

namespace FirstPrimes.HeightGap
variable {K : Type*} [Field K] [NumberField K]

abbrev View (K : Type*) [Field K] [NumberField K] := InfinitePlace K ⊕ FinitePlace K

def places (x : K) : Finset (View K) :=
  Finset.univ.disjSum (if h : x ≠ 0 then (FinitePlace.mulSupport_finite h).toFinset else ∅)

def logAt (v : View K) (x : K) : ℝ :=
  (match v with
    | .inl w => (w.mult : ℝ) * Real.log (w x)
    | .inr w => Real.log (w x)) / ((Module.finrank ℚ K : ℝ) * Real.log 2)

def share (v : View K) : ℝ :=
  (match v with
    | .inl w => (w.mult : ℝ)
    | .inr _ => 0) / (Module.finrank ℚ K : ℝ)

def up (v : View K) (x : K) : ℝ := max (logAt v x) 0
def down (v : View K) (x : K) : ℝ := max (-logAt v x) 0

def height (x : K) : ℝ := ∑ v ∈ places x, up v x

theorem outside {x : K} (hx : x ≠ 0) {v : View K} (hv : v ∉ places x) :
    logAt v x = 0 := by
  cases v with
  | inl w => simp [places] at hv
  | inr w =>
    have he : w x = 1 := by
      by_contra h
      apply hv
      simp [places,hx,Function.mem_mulSupport,h]
    simp [logAt,he]

theorem formula {x : K} (hx : x ≠ 0) :
    ∑ v ∈ places x, logAt v x = 0 := by
  let t := (FinitePlace.mulSupport_finite hx).toFinset
  have hp := NumberField.prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset (s := t) _ (by simp [t])] at hp
  have hi (w : InfinitePlace K) (_ : w ∈ Finset.univ) : w x ^ w.mult ≠ 0 :=
    pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'
  have hf (w : FinitePlace K) (_ : w ∈ t) : w x ≠ 0 := (FinitePlace.pos_iff.mpr hx).ne'
  have ht := congrArg Real.log hp
  rw [Real.log_mul (prod_ne_zero_iff.mpr hi) (prod_ne_zero_iff.mpr hf),
    Real.log_prod _ _ hi, Real.log_prod _ _ hf, Real.log_one] at ht
  simp only [Real.log_pow] at ht
  simp only [places, dif_pos hx, sum_disjSum, logAt, div_eq_mul_inv,
    ← Finset.sum_mul]
  exact mul_eq_zero_of_left ht _

theorem degree_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := by
  exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'

theorem share_sum {x : K} {S : Finset (View K)} (h : places x ⊆ S) :
    ∑ v ∈ S, share v = 1 := by
  have h0 : (∑ v ∈ places x, share v) = 1 := by
    simp only [places, sum_disjSum, share, sum_const_zero, add_zero,
      div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    exact mul_inv_cancel₀ degree_ne
  rw [← h0]
  symm
  apply sum_subset h
  intro v _ hv
  cases v with
  | inl w => simp [places] at hv
  | inr w => simp [share]


/-- The positive and negative place masses agree by the product formula. -/
theorem mass {x : K} (hx : x ≠ 0) :
    ∑ v ∈ places x, down v x = height x := by
  have h := formula hx
  rw [← Finset.sum_congr (s₁ := places x) (f := fun v => max (logAt v x) 0 - max (-logAt v x) 0) rfl (fun v _ => max_zero_sub_max_neg_zero_eq_self (logAt v x))] at h
  rw [sum_sub_distrib] at h
  exact (sub_eq_zero.mp h).symm

theorem height_nonneg (x : K) : 0 ≤ height x :=
  sum_nonneg fun _ _ => le_max_right _ _

/-- A candidate lower bound for the minimum distance from a half split.
Weights away from small places are zero. -/
def Separated (z : K) (η : ℝ) : Prop :=
  ∀ S ⊆ places z, height z * η ≤ |(∑ v ∈ S, down v z) - height z / 2|

def charge (z : K) (a : View K → Bool) (b : Bool) (v : View K) : ℝ :=
  if a v = b then down v z else 0

theorem heavy {z : K} {η : ℝ} (hz : z ≠ 0)
    (sep : Separated z η) (a : View K → Bool) :
    ∃ b : Bool, (1/2 + η) * height z ≤ ∑ v ∈ places z, charge z a b v := by
  let S := (places z).filter fun v => a v = true
  have h := sep S (filter_subset _ _)
  have h1 : ∑ v ∈ S, down v z = ∑ v ∈ places z, charge z a true v := by
    simp only [S,sum_filter,charge]
  have hh : (∑ v ∈ places z, charge z a true v) +
      (∑ v ∈ places z, charge z a false v) = height z := by
    rw [← sum_add_distrib, ← mass hz]
    apply sum_congr rfl
    intro i _
    cases hi : a i <;> simp [charge,hi]
  rw [h1] at h
  rcases le_abs.mp h with h|h
  · exact ⟨true, by linarith⟩
  · exact ⟨false, by linarith⟩


/-- Enlarging the finite set carrying a nonzero element adds zeros. -/
theorem extend {x : K} (hx : x ≠ 0) {S : Finset (View K)} (h : places x ⊆ S)
    (f : View K → ℝ) (zero : ∀ v, logAt v x = 0 → f v = 0) :
    ∑ v ∈ S, f v = ∑ v ∈ places x, f v :=
  (sum_subset h (fun v _ hv => zero v (outside hx hv))).symm

theorem extend_log {x : K} (hx : x ≠ 0) {S : Finset (View K)} (h : places x ⊆ S) :
    ∑ v ∈ S, logAt v x = 0 := by
  rw [extend hx h _ (fun _ h' => h'),formula hx]

theorem extend_up {x : K} (hx : x ≠ 0) {S : Finset (View K)} (h : places x ⊆ S) :
    ∑ v ∈ S, up v x = height x :=
  extend hx h _ fun v he => by simp [up, he]

theorem extend_charge {x : K} (hx : x ≠ 0) {S : Finset (View K)} (h : places x ⊆ S)
    (a : View K → Bool) (b : Bool) :
    ∑ v ∈ S, charge x a b v = ∑ v ∈ places x, charge x a b v :=
  extend hx h _ fun v he => by simp [charge, down, he]

/-- Product formula step for a nonzero approximation. The logarithm of the
denominator q is subtracted at *every* place. It costs nothing upon summation.
Here E includes its compensating cost at infinity. -/
theorem approximation {z q Z : K} (hz : z ≠ 0) (hq : q ≠ 0) (hZ : Z ≠ 0)
    {a : View K → Bool} {b : Bool} {η E m s t : ℝ} (hs : 0 ≤ s)
    (hsign : (1/2 + η) * height z ≤ ∑ v ∈ places z, charge z a b v)
    (bound : ∀ v, logAt v Z ≤ E * share v + m * up v z -
      s * charge z a b v - t * logAt v q) :
    height z * (s * (1/2 + η) - m) ≤ E := by
  let S := places z ∪ (places q ∪ places Z)
  have hz' : places z ⊆ S := subset_union_left
  have hq' : places q ⊆ S := subset_union_left.trans subset_union_right
  have hZ' : places Z ⊆ S := subset_union_right.trans subset_union_right
  have hb := Finset.sum_le_sum (s := S) (fun v _ => bound v)
  rw [extend_log hZ hZ', sum_sub_distrib, sum_sub_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, share_sum hz', extend_up hz hz',
    extend_charge hz hz' a b, extend_log hq hq'] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left hsign hs]

/-- Product formula step for an exact relation. The leading coefficient
of the auxiliary polynomial appears at every place and cancels. -/
theorem exact_relation {z lead : K} (hz : z ≠ 0) (hl : lead ≠ 0) {J : ℝ}
    (bound : ∀ v, up v z ≤ J * share v - logAt v lead) :
    height z ≤ J := by
  let S := places z ∪ places lead
  have hz' : places z ⊆ S := subset_union_left
  have hl' : places lead ⊆ S := subset_union_right
  have hb := Finset.sum_le_sum (s := S) (fun v _ => bound v)
  rwa [extend_up hz hz', sum_sub_distrib, ← mul_sum, share_sum hz',
    extend_log hl hl', mul_one, sub_zero] at hb

/-- For one common approximation pair giving two possible signs, either
the nonzero estimate holds or the exact-relation estimate holds. -/
theorem alternatives {z q lead : K} (hz : z ≠ 0) (hq : q ≠ 0) (hl : lead ≠ 0)
    (Z : Bool → K) (a : View K → Bool) {η E J m s t : ℝ} (hs : 0 ≤ s)
    (sep : Separated z η)
    (h₁ : ∀ b, Z b ≠ 0 → ∀ v, logAt v (Z b) ≤ E * share v + m * up v z -
      s * charge z a b v - t * logAt v q)
    (h₂ : ∀ b, Z b = 0 → ∀ v, up v z ≤ J * share v - logAt v lead) :
    height z * (s * (1/2 + η) - m) ≤ E ∨ height z ≤ J := by
  obtain ⟨b,hb⟩ := heavy hz sep a
  by_cases he : Z b = 0
  · exact Or.inr (exact_relation hz hl (h₂ b he))
  · exact Or.inl (approximation hz hq he hs hb (h₁ b he))

end FirstPrimes.HeightGap
end
