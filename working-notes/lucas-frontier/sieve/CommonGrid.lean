import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Combining near multiples at several integral levels.
Only a connected graph of sufficiently large common divisors is needed.
Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.CommonGrid

variable {b N M : ℕ} {j k : ℤ} {X E : ℝ} {s : Finset ℕ}

/-- An interval of length less than b contains at most one multiple of b. -/
theorem unique_multiple {v w : ℤ} (hv : (b:ℤ) ∣ v) (hw : (b:ℤ) ∣ w)
    (hE : 2*E < b) (h₁ : |(v:ℝ)-X| ≤ E) (h₂ : |(w:ℝ)-X| ≤ E) :
    v = w := by
  have h : |(v:ℝ) - w| < b := by
    have tri := abs_sub_le (v:ℝ) X w
    rw [abs_sub_comm X] at tri
    linarith
  have hi : |v-w| < (b:ℤ) := by exact_mod_cast h
  have ha : (v-w).natAbs < b := by
    rw [← Int.natCast_natAbs] at hi
    exact_mod_cast hi
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dvd_sub hv hw)
    (by simpa only [Int.natAbs_natCast] using ha))

theorem pair (hn : b ∣ N) (hm : b ∣ M) (hE : 2*E < b)
    (h₁ : |(N:ℝ)*j-X| ≤ E) (h₂ : |(M:ℝ)*k-X| ≤ E) :
    (N:ℤ)*j = (M:ℤ)*k :=
  unique_multiple (X:=X) (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hn) j)
    (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hm) k) hE
    (by simpa using h₁) (by simpa using h₂)

/-- A successful match at level N. We allow arbitrary signed multiples. -/
def Matched (N : ℕ) (X E : ℝ) : Prop :=
  ∃ v : ℤ, (N:ℤ) ∣ v ∧ |(v:ℝ)-X| ≤ E

/-- Graph connectivity by propagation of any predicate along edges.
A pair forms an edge if they share some divisor larger than 2E. -/
def Linked (s : Finset ℕ) (E : ℝ) : Prop :=
  ∀ A : ℕ → Prop, (∃ N ∈ s, A N) →
    (∀ N ∈ s, ∀ M ∈ s, A N → (∃ b : ℕ, b ∣ N ∧ b ∣ M ∧ 2*E < b) → A M) →
    ∀ N ∈ s, A N

theorem linked_of_common (hb : ∀ N ∈ s, b ∣ N) (hE : 2*E < b) :
    Linked s E := by
  rintro A ⟨N,hn,hA⟩ step M hm
  exact step N hn M hm hA ⟨b,hb N hn,hb M hm,hE⟩

/-- Every matching multiple at any one level works at all levels. -/
theorem propagate (link : Linked s E) (all : ∀ M ∈ s, Matched M X E)
    (hn : N ∈ s) {v : ℤ} (hv : (N:ℤ) ∣ v) (hx : |(v:ℝ)-X| ≤ E) :
    ((s.lcm id : ℕ) : ℤ) ∣ v := by
  apply Int.natCast_dvd.mpr
  apply Finset.lcm_dvd
  have h : ∀ M ∈ s, (M:ℤ) ∣ v := by
    apply link (fun M => (M:ℤ) ∣ v) ⟨N,hn,hv⟩
    rintro L _ M hm hl ⟨d,hdl,hdm,hd⟩
    obtain ⟨w,hw,hy⟩ := all M hm
    have eq := unique_multiple ((Int.natCast_dvd_natCast.mpr hdl).trans hl)
      ((Int.natCast_dvd_natCast.mpr hdm).trans hw) hd hx hy
    exact eq.symm ▸ hw
  exact fun M hm => Int.natCast_dvd.mp (h M hm)

/-- For a nonempty connected set of levels, the product of local tests
is exactly the single least-common-multiple test. -/
theorem matched_lcm_iff (ne : s.Nonempty) (link : Linked s E) :
    Matched (s.lcm id) X E ↔ ∀ M ∈ s, Matched M X E := by
  constructor
  · rintro ⟨v,hv,hx⟩ M hm
    exact ⟨v,(Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm (f:=id) hm)).trans hv,hx⟩
  · intro all
    obtain ⟨N,hn⟩ := ne
    obtain ⟨v,hv,hx⟩ := all N hn
    exact ⟨v,propagate link all hn hv hx,hx⟩

theorem matched_lcm_of_common (ne : s.Nonempty) (hb : ∀ N ∈ s, b ∣ N)
    (hE : 2*E < b) (all : ∀ M ∈ s, Matched M X E) : Matched (s.lcm id) X E :=
  (matched_lcm_iff ne (linked_of_common hb hE)).mpr all

/-- A target strictly between consecutive neighborhoods must miss
at least one of the original levels. -/
theorem gap (ne : s.Nonempty) (link : Linked s E) (r : ℤ)
    (lo : (r:ℝ) * s.lcm id + E < X)
    (hi : X + E < ((r:ℝ)+1) * s.lcm id) :
    ∃ M ∈ s, ¬ Matched M X E := by
  by_contra! all
  obtain ⟨v,⟨k,rfl⟩,hv⟩ := (matched_lcm_iff ne link).mpr all
  push_cast at hv
  have hb := abs_le.mp hv
  rcases le_or_gt k r with hr | hr
  · have h := mul_le_mul_of_nonneg_right (Int.cast_le.mpr hr)
      (Nat.cast_nonneg (α:=ℝ) (s.lcm id))
    nlinarith only [h,lo,hb.1]
  · have hk : (r:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast Int.add_one_le_of_lt hr
    have h := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (s.lcm id))
    nlinarith only [h,hi,hb.2]

variable {n L : ℕ} {x c C : ℝ}

/-- The analytic input is explicit and allows a real exponent C. -/
def LowerBound (x c C : ℝ) : Prop :=
  ∀ t : ℕ, 0 < t → ∀ j : ℤ, c / (t:ℝ)^C ≤ |x*t - j|

/-- Cancelling the common factor L in k/n gives a denominator n/L.
The reduction gains one more factor of L from the absolute error. -/
theorem power_bound (lower : LowerBound x c C) (hn : 0 < n)
    (dn : L ∣ n) (dk : (L:ℤ) ∣ k) (near : |x*n - k| ≤ E) :
    c * (L:ℝ)^(C+1) ≤ E * (n:ℝ)^C := by
  obtain ⟨t,rfl⟩ := dn
  obtain ⟨j,rfl⟩ := dk
  have ht := Nat.pos_of_mul_pos_left hn
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hL : 0 < (L:ℝ) := by exact_mod_cast Nat.pos_of_mul_pos_right hn
  have hl := (div_le_iff₀ (Real.rpow_pos_of_pos ht' C)).mp (lower t ht j)
  push_cast at near
  rw [show x*((L:ℝ)*t) - L*j = L*(x*t - j) by ring, abs_mul, abs_of_pos hL] at near
  rw [Nat.cast_mul, Real.mul_rpow hL.le ht'.le, Real.rpow_add_one hL.ne']
  calc
    _ ≤ |x*t - j| * (t:ℝ)^C * ((L:ℝ)^C * L) :=
      mul_le_mul_of_nonneg_right hl (mul_nonneg (Real.rpow_nonneg hL.le C) hL.le)
    _ = (L * |x*t - j|) * ((L:ℝ)^C * (t:ℝ)^C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right near
      (mul_nonneg (Real.rpow_nonneg hL.le C) (Real.rpow_nonneg ht'.le C))

theorem divisor_bound (lower : LowerBound x c C) (hc : 0 < c) (hC : 0 < C+1)
    (hn : 0 < n) (dn : L ∣ n) (dk : (L:ℤ) ∣ k) (near : |x*n - k| ≤ E) :
    (L:ℝ) ≤ (E * (n:ℝ)^C / c)^(1/(C+1)) := by
  have h := power_bound lower hn dn dk near
  have hE := (abs_nonneg _).trans near
  rw [one_div]
  apply (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _)
    (div_nonneg (mul_nonneg hE (Real.rpow_nonneg (Nat.cast_nonneg _) C)) hc.le) hC).mpr
  exact (le_div_iff₀ hc).mpr (by rwa [mul_comm])

/-- If all levels divide n and each admits a match, their LCM is a
common divisor of n and one matching integer. -/
theorem lcm_divides (ne : s.Nonempty) (link : Linked s E)
    (levels : ∀ M ∈ s, M ∣ n) (all : ∀ M ∈ s, Matched M X E) :
    s.lcm id ∣ n ∧ ∃ k : ℤ, ((s.lcm id : ℕ):ℤ) ∣ k ∧ |X - k| ≤ E := by
  obtain ⟨k,dk,near⟩ := (matched_lcm_iff ne link).mpr all
  exact ⟨Finset.lcm_dvd levels,k,dk,by rwa [abs_sub_comm]⟩

theorem lcm_bound (lower : LowerBound x c C) (hc : 0 < c) (hC : 0 < C+1)
    (hn : 0 < n) (ne : s.Nonempty) (link : Linked s E)
    (levels : ∀ M ∈ s, M ∣ n) (all : ∀ M ∈ s, Matched M (x*n) E) :
    ((s.lcm id : ℕ):ℝ) ≤ (E * (n:ℝ)^C / c)^(1/(C+1)) := by
  obtain ⟨dn,k,dk,near⟩ := lcm_divides ne link levels all
  exact divisor_bound lower hc hC hn dn dk near

#print axioms power_bound
#print axioms divisor_bound
#print axioms lcm_divides
#print axioms lcm_bound
#print axioms gap
#print axioms unique_multiple
#print axioms pair
#print axioms propagate
#print axioms matched_lcm_iff
#print axioms matched_lcm_of_common

end FirstPrimes.CommonGrid
