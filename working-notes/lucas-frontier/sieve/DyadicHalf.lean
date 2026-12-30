import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Normalized Frobenius differences at a dyadic place. -/
namespace FirstPrimes.DyadicHalf
variable {R k : Type*} [CommRing R]

theorem half_identity {l L b B : R} (h : l - l^2 = b) (H : L - L^2 = B) :
    B - b^2 = (L-l^2)*(1-L-l^2) + 2*b*l^2 := by
  rw [← h, ← H]
  ring

/-- An integral lift of the normalized Frobenius difference.
Only its residue is used. -/
def Digit (σ : R →+* R) (x d : R) : Prop := σ x - x^2 = 2*x^2*d

variable {σ : R →+* R} {b l db dl : R} [IsDomain R]

theorem digit_identity (h2 : (2:R) ≠ 0) (h : l-l^2 = b)
    (hb : Digit σ b db) (hl : Digit σ l dl) :
    b^2*db = l^2*dl*(1-σ l-l^2) + b*l^2 := by
  have H : σ l - (σ l)^2 = σ b := by rw [← h, map_sub, map_pow]
  apply mul_left_cancel₀ h2
  unfold Digit at hb hl
  rw [← mul_assoc, ← hb, half_identity h H, hl]
  ring

variable [Field k] {ρ : R →+* k}

theorem digit_half (h2 : (2:R) ≠ 0) (hρ : (2:k) = 0) (h : l-l^2 = b)
    (hb : Digit σ b db) (hl : Digit σ l dl) (hu : ρ l ≠ 0) :
    ρ dl = ρ b + (1-ρ l)^2 * ρ db := by
  have hmul := congrArg ρ (digit_identity h2 h hb hl)
  have hL := congrArg ρ (show σ l - l^2 = 2*l^2*dl from hl)
  simp only [map_sub, map_mul, map_pow, map_ofNat, hρ, zero_mul, sub_eq_zero] at hL
  have hcancel : 1 - ρ (σ l) - (ρ l)^2 = 1 := by
    rw [hL]
    linear_combination - (ρ l)^2 * hρ
  simp only [map_add, map_mul, map_sub, map_one, map_pow, hcancel, mul_one] at hmul
  have hB : ρ b = ρ l * (1-ρ l) := by rw [← h, map_sub, map_pow]; ring
  apply mul_left_cancel₀ (pow_ne_zero 2 hu)
  rw [hB] at hmul ⊢
  linear_combination -hmul - ((ρ l)^2 * (ρ l * (1-ρ l))) * hρ

theorem digit_complement (h2 : (2:R) ≠ 0) (hρ : (2:k) = 0) (h : l-l^2 = b)
    (hb : Digit σ b db) (hl : Digit σ (1-l) dl) (hu : ρ (1-l) ≠ 0) :
    ρ dl = ρ b + (ρ l)^2 * ρ db := by
  have h' : 1-l-(1-l)^2 = b := by rw [← h]; ring
  simpa only [map_sub, map_one, sub_sub_cancel] using digit_half h2 hρ h' hb hl hu

end FirstPrimes.DyadicHalf
