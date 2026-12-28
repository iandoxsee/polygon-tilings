import FirstPrimes.MobiusParity
import Mathlib.Algebra.BigOperators.Fin

/-! From the full rational sums D to both transfer identities of §5. -/
namespace FirstPrimes.TripleLift
open FirstPrimes.SawMove FirstPrimes.MobiusParity Finset

def D (v : ℕ) (c d : ℤ) : ℚ :=
  v * ∑ j ∈ range v, A (c * (j/(v : ℚ))) * A (d * (j/(v : ℚ)))

theorem triple (v : ℕ) (hv : 0 < v) (c d : ℤ) (hc : (c : ZMod 3) ≠ 0) :
    D (3*v) c (3*d) = 3*D v c d := by
  have hp : 0 < (v : ℚ) := by exact_mod_cast hv
  let F (j : ℕ) := A (c * (j/((3*v:ℕ):ℚ))) * A ((↑(3*d:ℤ):ℚ) * (j/((3*v:ℕ):ℚ)))
  have h (j : ℕ) : F j + F (v+j) + F (v+v+j) = A (c * (j/(v : ℚ))) * A (d * (j/(v : ℚ))) := by
    have b := one_fiber 3 c d hc ((j : ℚ)/(3*v))
    let T (r : ZMod 3) := A (c*(j/(3*(v : ℚ))+r.val/(3:ℚ))) *
      A (3*d*(j/(3*(v : ℚ))+r.val/(3:ℚ)))
    norm_num only [Nat.cast_ofNat] at b
    change ∑ r : Fin 3, T r = _ at b
    rw [Fin.sum_univ_three] at b
    have eq (r : Fin 3) : T r = F (r.val*v+j) := by
      unfold T F
      push_cast
      have he : (j:ℚ)/(3*v)+ (r : ZMod 3).val/3 = (r.val*v+(j:ℚ))/(3*v) := by
        change (j:ℚ)/(3*v) + (r.val : ℚ)/3 = _
        field_simp
        ring
      erw [he]
    simp only [eq, Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 by rfl,
      zero_mul,zero_add,one_mul,two_mul,show (3:ℚ)*(j/(3*(v : ℚ))) = j/v by field_simp] at b
    exact b
  have E := sum_congr (s₁ := range v) rfl (fun j _ => h j)
  simp only [sum_add_distrib] at E
  change (↑(3*v:ℕ):ℚ) * ∑ j ∈ range (3*v), F j = 3*D v c d
  have er : 3*v = v+v+v := by omega
  rw [er,sum_range_add,sum_range_add,E]
  unfold D
  push_cast
  ring

/-- Common-denominator normalization. This is 2k U*_v. -/
def scaled (k v : ℕ) (c d : ℤ) : ℚ := k * (D v c d - D v c (2*d))

theorem lift_scaled (k v : ℕ) (hv : 0 < v) (c : ℤ) (hc : (c : ZMod 3) ≠ 0) :
    scaled (3*k) (3*v) c 3 = 9 * scaled k v c 1 := by
  have e1 := triple v hv c 1 hc
  have e2 := triple v hv c 2 hc
  norm_num at e1 e2
  unfold scaled
  norm_num
  rw [e1,e2]
  ring

/-- The function is only specified on positive divisors of the level. -/
def Values (k : ℕ) (c d : ℤ) (f : ℤ → ℤ) : Prop :=
  ∀ z : ℤ, ∀ v : ℕ, 0 < v → (k:ℤ) = z*v → (f z : ℚ) = scaled k v c d

theorem support {R : ℤ → Prop} {k : ℕ} {ps : List ℤ} {x : ℤ}
    (pos : 0 < k) (dvd : x * ps.prod ∣ (k : ℤ)) (xp : 0 < x)
    (hp : ∀ p ∈ ps, 0 < p)
    (h : ∀ z : ℤ, ∀ v : ℕ, 0 < v → (k : ℤ) = z*v → R z) : OnCube R ps x := by
  induction ps generalizing x with
  | nil =>
    simp only [List.prod_nil,mul_one] at dvd
    obtain ⟨v,hv⟩ := dvd
    have hvp : 0 < v := pos_of_mul_pos_right (by rw [← hv]; exact_mod_cast pos) xp.le
    exact h x v.toNat (by omega) (by rw [Int.toNat_of_nonneg hvp.le];exact hv)
  | cons p ps ih =>
    rw [List.prod_cons] at dvd
    have ht : ∀ q ∈ ps, 0 < q := fun q hq => hp q (by simp [hq])
    refine ⟨ih ?_ xp ht, ih ?_ (mul_pos (hp p (by simp)) xp) ht⟩
    · rw [mul_left_comm] at dvd
      exact dvd_trans (dvd_mul_left _ p) dvd
    · rwa [mul_assoc,mul_left_comm]

theorem adjoined_bit {k : ℕ} {ps : List ℤ} {c b e : ℤ} {f g a h : ℤ → ℤ}
    (pos : 0 < k) (dvd : ps.prod ∣ (k : ℤ)) (hp : ∀ p ∈ ps, 0 < p)
    (len : 2 ≤ ps.length) (hc : (c : ZMod 3) ≠ 0)
    (vf : Values k c 1 f) (vg : Values k c 3 g) (vh : Values (3*k) c 3 h)
    (hf : Fits f a ps 1 b) (hg : Fits g a ps 1 e) :
    bit (3::ps) h = bit ps (weighted f) + bit ps (weighted g) := by
  apply adjoin hf hg len
  · apply support pos (by simpa using dvd) (by decide) hp
    intro z v hv eq
    have left := vh (1*z) (3*v) (by omega) (by push_cast;rw [eq];ring)
    rw [lift_scaled k v hv c hc, ← vf z v hv eq] at left
    exact_mod_cast left
  · apply support pos (by simpa using dvd) (by decide) hp
    intro z v hv eq
    have left := vh (3*z) v hv (by push_cast; rw [eq];ring)
    have id : scaled (3*k) v c 3 = 3 * scaled k v c 3 := by
      unfold scaled
      push_cast
      ring
    rw [id,← vg z v hv eq] at left
    exact_mod_cast left

theorem paired_bit {k : ℕ} {ps : List ℤ} {c b e : ℤ} {f g a h : ℤ → ℤ}
    (pos : 0 < k) (dvd : ps.prod ∣ (k : ℤ)) (hp : ∀ p ∈ ps, 0 < p)
    (len : 2 ≤ ps.length) (hc : (c : ZMod 3) ≠ 0)
    (vg : Values (3*k) c 3 g) (vh : Values k c 1 h)
    (hf : Fits f a ps 1 b) (hg : Fits g a ps 1 e) :
    bit ps f + bit ps h = bit ps (weighted f) + bit ps (weighted g) := by
  apply paired hf hg len
  apply support pos (by simpa using dvd) (by decide) hp
  intro z v hv eq
  have left := vg (1*z) (3*v) (by omega) (by push_cast;rw [eq];ring)
  rw [lift_scaled k v hv c hc,← vh z v hv eq] at left
  exact_mod_cast left

end FirstPrimes.TripleLift
