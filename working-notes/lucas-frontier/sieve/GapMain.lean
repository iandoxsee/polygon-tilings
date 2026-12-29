import GapConstants
import GapPlaces

/-! Choosing the matching sign and the degree, then combining the two branches. -/
noncomputable section
open NumberField Finset
open scoped Classical
namespace FirstPrimes.HeightGap
variable {K : Type*} [Field K] [NumberField K]

def gap (z : K) : ℝ :=
  (places z).powerset.inf' ⟨∅, by simp⟩
    (fun S => |(∑ v ∈ S, down v z) / height z - 1/2|)

theorem gap_nonneg (z : K) : 0 ≤ gap z :=
  Finset.le_inf' _ _ (fun _ _ => abs_nonneg _)

theorem gap_le (z : K) : gap z ≤ 1/2 := by
  unfold gap
  apply le_trans (Finset.inf'_le _ (show ∅ ∈ (places z).powerset by simp))
  norm_num

theorem gap_separated {z : K} (hh : 0 < height z) : Separated z (gap z) := by
  intro S hS
  have h : gap z ≤ |(∑ v ∈ S, down v z) / height z - 1/2| :=
    Finset.inf'_le _ (mem_powerset.mpr hS)
  apply (mul_le_mul_of_nonneg_left h hh.le).trans
  have e : height z * ((∑ v ∈ S, down v z) / height z - 1/2) =
      (∑ v ∈ S, down v z) - height z / 2 := by
    field_simp
  rw [← e, abs_mul, abs_of_pos hh]

def radius (d : ℕ) (η : ℝ) := ⌈(d : ℝ)/(2*η) + (d-1:ℝ)/2⌉₊

theorem radius_bounds {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη : 0 < η) :
    (d : ℝ) ≤ (2*(radius d η : ℝ)-d+1)*η ∧
    (2*(radius d η : ℝ)-d+1)*η - d ≤ 2*η := by
  have hh : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hb : 0 ≤ (d : ℝ)/(2*η) + (d-1:ℝ)/2 := by
    apply add_nonneg (by positivity)
    linarith
  have lo := Nat.le_ceil ((d : ℝ)/(2*η) + (d-1:ℝ)/2)
  have hi := Nat.ceil_lt_add_one hb
  have eq : (d : ℝ)/(2*η)*(2*η) = d := div_mul_cancel₀ _ (by positivity)
  unfold radius
  constructor
  · linarith only [mul_le_mul_of_nonneg_right lo (show 0 ≤ 2*η by positivity),eq]
  · linarith only [mul_le_mul_of_nonneg_right hi.le (show 0 ≤ 2*η by positivity),eq]

theorem log_bound (r : ℕ) (hr : 2 ≤ r) : Real.logb 2 (r+1 : ℝ) ≤ 1+(r:ℝ)/2 := by
  have he : ((r:ℝ)+1)^2 ≤ 2^(r+2) := by
    induction r, hr using Nat.le_induction with
    | base => norm_num
    | succ r hr ih =>
      have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
      rw [show r+1+2=r+2+1 from by omega,pow_succ (2:ℝ) (r+2)]
      push_cast
      nlinarith
  have hv := Real.logb_le_logb_of_le (show 1 < (2:ℝ) by norm_num) (by positivity) he
  have h22 : Real.logb 2 2 = 1 := by
    unfold Real.logb
    exact div_self (Real.log_pos (by norm_num)).ne'
  rw [Real.logb_pow,Real.logb_pow,h22] at hv
  push_cast at hv
  linarith

/-- §4, with the exact integer degree choice. -/
theorem constants {d : ℕ} (hd : 2 ≤ d) {η C ρ H : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1/2) (hc : 0 ≤ C) (hp : 0 ≤ ρ)
    (r : ℕ) (he : r = radius d η)
    (L : ℝ) (hl : L = Real.logb 2 (r+1 : ℝ))
    (bound : H * ((2*(r:ℝ)-d+1)*(1/2+η) - (r + (d:ℝ)/2)) ≤ E d r L C ρ ∨
      H ≤ J d r L C ρ) :
    H*η^2 ≤ d * factor C ρ := by
  let s := 2*(r:ℝ)-d+1
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  obtain ⟨lo,hi⟩ := radius_bounds hd hη
  rw [← he] at lo hi
  change (d:ℝ) ≤ s*η at lo
  change s*η - d ≤ 2*η at hi
  have hs : 2*(d:ℝ) ≤ s := by
    by_contra! ht
    nlinarith [mul_lt_mul_of_pos_right ht hη]
  have hrd : (d:ℝ) ≤ r := by unfold s at hs; linarith
  have hr2 : 2 ≤ r := by exact_mod_cast hd'.trans hrd
  have hlog := log_bound r hr2
  rw [← hl] at hlog
  obtain ⟨h₁,h₂⟩ := envelopes (Nat.cast_nonneg d) hrd hlog hc ρ (show s = _ from rfl)
  rcases bound with h|h
  · exact e_final hd' hs hc hp h₁ hη' hi lo (by unfold s; linarith only [h])
  · have hcase : 3 ≤ (d:ℝ) ∨ (d:ℝ) = 2 ∧ (s-2 = 3 ∨ 5 ≤ s-2) := by
      rcases eq_or_lt_of_le hd with rfl|h3
      · right
        norm_num [s]
        rcases eq_or_lt_of_le hr2 with rfl|h3
        · unfold s at hs; norm_num at hs
        have hr3 : 3 ≤ r := by omega
        rcases eq_or_lt_of_le hr3 with rfl|h4
        · left; norm_num
        · right
          have hh : 4 ≤ (r:ℝ) := by exact_mod_cast (show 4 ≤ r by omega)
          linarith
      · left
        exact_mod_cast (show 3 ≤ d by omega)
    exact j_final hd' (by linarith) hcase hc hp hη.le hη' (by linarith) h₂ h


/-- The local hypotheses needed only when the gap is positive.
The signs can be chosen independently at each place, *before* the
heavy global sign is chosen by the proof. -/
def LocalBounds (z : K) (d : ℕ) (C ρ : ℝ) : Prop :=
  let r : ℝ := radius d (gap z)
  let L := Real.logb 2 (r+1)
  let s := 2*r-d+1
  ∃ (q lead : K) (Z : Bool → K) (a : View K → Bool), q ≠ 0 ∧ lead ≠ 0 ∧
    (∀ b, Z b ≠ 0 → ∀ v, logAt v (Z b) ≤ E d r L C ρ * share v +
      (r+(d:ℝ)/2) * up v z - s * charge z a b v - (r-d+1) * logAt v q) ∧
    (∀ b, Z b = 0 → ∀ v, up v z ≤ J d r L C ρ * share v - logAt v lead)

/-- The global bound in bits from the two local alternatives, d ≥ 2.
No assumed product formula, dominant sign, rounding inequality or numerical
envelope is needed. The polynomial construction and local analysis are inputs. -/
theorem height_gap {z : K} (hz : z ≠ 0) {d : ℕ} (hd : 2 ≤ d)
    {C ρ : ℝ} (hc : 0 ≤ C) (hp : 0 ≤ ρ)
    (hlocal : 0 < gap z → LocalBounds z d C ρ) :
    height z * gap z ^ 2 ≤ d * (3*(1+C)+ρ) := by
  rcases (height_nonneg z).eq_or_lt with hh|hh
  · rw [← hh,zero_mul]; positivity
  rcases (gap_nonneg z).eq_or_lt with hg|hg
  · rw [← hg,zero_pow (by decide : 2 ≠ 0),mul_zero]; positivity
  obtain ⟨q,lead,Z,a,hq,hl,h₁,h₂⟩ := hlocal hg
  have hs : 0 ≤ 2*(radius d (gap z):ℝ)-d+1 := by
    have h0 := (radius_bounds hd hg).1
    by_contra! ha
    exact (mul_neg_of_neg_of_pos ha hg).not_ge ((Nat.cast_nonneg d).trans h0)
  exact constants hd hg (gap_le z) hc hp _ rfl _ rfl
    (alternatives hz hq hl Z a hs (gap_separated hh) h₁ h₂)

/-- Degree one needs only the nonzero branch, with s=1 and m=1/2. -/
theorem linear {z q : K} (hz : z ≠ 0) (hq : q ≠ 0)
    (Z : Bool → K) (a : View K → Bool) {C ρ : ℝ} (hc : 0 ≤ C) (hp : 0 ≤ ρ)
    (hne : ∀ b, Z b ≠ 0)
    (h : ∀ b v, logAt v (Z b) ≤ (3+2*C+ρ)*share v + (1/2)*up v z -
      1 * charge z a b v - 1 * logAt v q) :
    height z * gap z ^ 2 ≤ 3*(1+C)+ρ := by
  rcases (height_nonneg z).eq_or_lt with hh|hh
  · rw [← hh,zero_mul]; positivity
  obtain ⟨b,hb⟩ := heavy hz (gap_separated hh) a
  have h0 := approximation hz hq (hne b) zero_le_one hb (h b)
  have h1 : height z * gap z ≤ 3+2*C+ρ := by linarith only [h0]
  have h2 := mul_le_mul_of_nonneg_left (gap_le z) (mul_nonneg hh.le (gap_nonneg z))
  linarith

end FirstPrimes.HeightGap
end
