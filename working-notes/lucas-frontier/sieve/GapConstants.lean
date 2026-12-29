import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! The constant 3 in the square-value height bound. -/
noncomputable section
namespace FirstPrimes.HeightGap

def ell (d r L C ρ : ℝ) : ℝ :=
  ((1 + C + ρ / 2) * (r * (r+1) + (r-d)*(r-d+1)) +
    (r-d)*(2 + L/2 + d/2)) / (d+1)

def E (d r L C ρ : ℝ) : ℝ :=
  ell d r L C ρ + 1 + C + L + d / 2 + (2 + 2*C + ρ)*(r-d+1)

def J (d r L C ρ : ℝ) : ℝ :=
  2 * ell d r L C ρ + 1 + 2*C + 2*L + d + d*ρ

def factor (C ρ : ℝ) : ℝ := 3*(1+C)+ρ

def e₀ (d s : ℝ) := 9*s^2+(24*d+38)*s-d^2+16*d+17
def e₁ (d s : ℝ) := 4*s^2+(8*d+8)*s-4*d^2+4
def j₀ (d t : ℝ) := 18*t^2+(16*d+116)*t+30*d^2+48*d+146
def j₁ (d t : ℝ) := 8*t^2+32*t+24*d^2+16*d+24

variable {d r L C ρ s t η H : ℝ}

theorem envelopes (hd : 0 ≤ d) (hr : d ≤ r) (hl : L ≤ 1+r/2)
    (hc : 0 ≤ C) (ρ : ℝ) (h : s = 2*r-d+1) :
    16*(d+1) * E d r L C ρ ≤ (1+C)*e₀ d s + ρ*e₁ d s ∧
    16*(d+1) * J d r L C ρ ≤ (1+C)*j₀ d (s-2) + ρ*j₁ d (s-2) := by
  subst s
  let b := r-d
  let u := 1+r/2-L
  have hb : 0 ≤ b := sub_nonneg.mpr hr
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hn : d+1 ≠ 0 := by positivity
  constructor
  · rw [← sub_nonneg, show
        (1+C)*e₀ d (2*r-d+1) + ρ*e₁ d (2*r-d+1) - 16*(d+1)*E d r L C ρ =
        4*(4*C*d^2 + 5*C*d*b + 8*C*d + C*b^2 + 12*C*b + 4*C + 4*d*u + 2*b*u + 4*u)
        by unfold e₀ e₁ E ell b u; field_simp; ring]
    positivity
  · rw [← sub_nonneg, show
        (1+C)*j₀ d (2*r-d+1-2) + ρ*j₁ d (2*r-d+1-2) - 16*(d+1)*J d r L C ρ =
        8*(4*C*d^2 + 5*C*d*b + 6*C*d + C*b^2 + 12*C*b + 2*C + 4*d*u + 2*b*u + 4*u)
        by unfold j₀ j₁ J ell b u; field_simp; ring]
    positivity

theorem e_envelope (hd : 2 ≤ d) (hs : 2*d ≤ s) :
    2*d*e₀ d s ≤ 16*3*(d+1)*s^2 ∧ 2*d*e₁ d s ≤ 16*(d+1)*s^2 := by
  let x := d-2
  let y := s-2*d
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hy : 0 ≤ y := sub_nonneg.mpr hs
  constructor
  · rw [← sub_nonneg, show 16*3*(d+1)*s^2 - 2*d*e₀ d s =
      26*x^3 + 72*x^2*y + 164*x^2 + 30*x*y^2 + 404*x*y + 310*x + 108*y^2 + 520*y + 172
      by unfold x y e₀; ring]
    positivity
  · rw [← sub_nonneg, show 16*(d+1)*s^2 - 2*d*e₁ d s =
      8*x^3 + 16*x^2*y + 80*x^2 + 8*x*y^2 + 112*x*y + 216*x + 32*y^2 + 160*y + 176
      by unfold x y e₁; ring]
    positivity

theorem j_envelope (hd : 3 ≤ d) (ht : 2*d ≤ t) :
    d*j₀ d t ≤ 16*3*(d+1)*t^2 ∧ d*j₁ d t ≤ 16*(d+1)*t^2 := by
  let x := d-3
  let y := t-2*d
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hy : 0 ≤ y := sub_nonneg.mpr ht
  constructor
  · rw [← sub_nonneg, show 16*3*(d+1)*t^2 - d*j₀ d t =
      58*x^3 + 104*x^2*y + 434*x^2 + 30*x*y^2 + 700*x*y + 892*x + 138*y^2 + 1164*y + 336
      by unfold x y j₀; ring]
    positivity
  · rw [← sub_nonneg, show 16*(d+1)*t^2 - d*j₁ d t =
      8*x^3 + 32*x^2*y + 56*x^2 + 8*x*y^2 + 224*x*y + 96*x + 40*y^2 + 384*y
      by unfold x y j₁; ring]
    positivity

theorem j_boundary (ht : 5 ≤ t) :
    2*j₀ 2 t ≤ 16*3*(2+1)*t^2 ∧ 2*j₁ 2 t ≤ 16*(2+1)*t^2 := by
  let y := t-5
  have hy : 0 ≤ y := sub_nonneg.mpr ht
  constructor
  · rw [← sub_nonneg, show 16*3*(2+1)*t^2 - 2*j₀ 2 t =
      108*y^2 + 784*y + 496 by unfold y j₀; ring]
    positivity
  · rw [← sub_nonneg, show 16*(2+1)*t^2 - 2*j₁ 2 t =
      32*y^2 + 256*y + 176 by unfold y j₁; ring]
    positivity


theorem e_final (hd : 2 ≤ d) (hs : 2*d ≤ s)
    (hc : 0 ≤ C) (hp : 0 ≤ ρ)
    (henv : 16*(d+1) * E d r L C ρ ≤ (1+C)*e₀ d s + ρ*e₁ d s)
    (hη : η ≤ 1/2) (hr : s*η - d ≤ 2*η) (hl : d ≤ s*η)
    (h : H * (s*η-d+1/2) ≤ E d r L C ρ) :
    H*η^2 ≤ d * factor C ρ := by
  have hd' : 0 < d := by linarith
  have hf : 0 ≤ factor C ρ := by unfold factor; positivity
  have he : 2*d*E d r L C ρ ≤ factor C ρ*s^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 16*(d+1) by positivity)
    obtain ⟨h₀,h₁⟩ := e_envelope hd hs
    unfold factor
    linarith only [mul_le_mul_of_nonneg_left henv (show 0 ≤ 2*d by positivity),
      mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 1+C by positivity),
      mul_le_mul_of_nonneg_left h₁ hp]
  have hη' : s^2*η^2 ≤ 2*d^2*(s*η-d+1/2) := by
    have hi : 0 ≤ 2*d^2-d-s*η := by nlinarith [sq_nonneg (d-2)]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) hi]
  apply le_of_mul_le_mul_left _ (show 0 < 2*d*(s*η-d+1/2) from
    mul_pos (by positivity) (by linarith))
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*d*η^2 by positivity),
    mul_le_mul_of_nonneg_right he (sq_nonneg η),
    mul_le_mul_of_nonneg_left hη' hf]

theorem j_final (hd : 2 ≤ d) (ht : 0 ≤ t)
    (hcase : 3 ≤ d ∨ d = 2 ∧ (t = 3 ∨ 5 ≤ t))
    (hc : 0 ≤ C) (hp : 0 ≤ ρ) (hη : 0 ≤ η) (hη' : η ≤ 1/2) (hr : t*η ≤ d)
    (henv : 16*(d+1)*J d r L C ρ ≤ (1+C)*j₀ d t + ρ*j₁ d t)
    (h : H ≤ J d r L C ρ) :
    H*η^2 ≤ d * factor C ρ := by
  have hd' : 0 < d := by linarith
  have hf : 0 ≤ factor C ρ := by unfold factor; positivity
  have step (x : ℝ) (htx : t ≤ x) (hx : x*η ≤ d)
      (bound : d*j₀ d x ≤ 16*3*(d+1)*x^2 ∧ d*j₁ d x ≤ 16*(d+1)*x^2) :
      H*η^2 ≤ d * factor C ρ := by
    have hx0 := ht.trans htx
    have hm : (1+C)*j₀ d t + ρ*j₁ d t ≤ (1+C)*j₀ d x + ρ*j₁ d x := by
      unfold j₀ j₁
      gcongr
    have he : d*J d r L C ρ ≤ factor C ρ*x^2 := by
      apply le_of_mul_le_mul_left _ (show 0 < 16*(d+1) by positivity)
      unfold factor
      linarith only [mul_le_mul_of_nonneg_left (henv.trans hm) hd'.le,
        mul_le_mul_of_nonneg_left bound.1 (show 0 ≤ 1+C by positivity),
        mul_le_mul_of_nonneg_left bound.2 hp]
    apply le_of_mul_le_mul_left _ hd'
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ d*η^2 by positivity),
      mul_le_mul_of_nonneg_right he (sq_nonneg η),
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ (mul_nonneg hx0 hη) hd'.le).mpr hx) hf]
  rcases hcase with h3|⟨rfl,h2⟩
  · rcases le_total t (2*d) with h0|h0
    · exact step (2*d) h0 (by nlinarith) (j_envelope h3 le_rfl)
    · exact step t le_rfl hr (j_envelope h3 h0)
  · rcases h2 with rfl|hb
    · have he : J 2 r L C ρ ≤ 4*2*factor C ρ := by
        unfold j₀ j₁ at henv
        unfold factor
        linarith only [henv,hc,hp]
      have he' : η^2 ≤ (1/2:ℝ)^2 := (sq_le_sq₀ hη (by norm_num)).mpr hη'
      linarith only [mul_le_mul_of_nonneg_right (h.trans he) (sq_nonneg η),
        mul_le_mul_of_nonneg_left he' hf]
    · exact step t le_rfl hr (j_boundary hb)

end FirstPrimes.HeightGap
end
