import LucasEndpoint
import Mathlib.Analysis.Complex.ExponentialBounds
/- Numerical part of the spectral draft. No spectral height theorem is assumed by
   the uniform theorem in Scale39. This file does not prove the arithmetic inputs. -/
namespace Granville.Spectral39
open Finset

/-- If two failing labels must be congruent modulo six, at most two fail. -/
theorem rotationCount (bad : Finset (Fin 12))
    (same : ∀ i ∈ bad, ∀ j ∈ bad, i.val % 6 = j.val % 6) :
    10 ≤ (univ \ bad).card := by
  have h : bad.card ≤ 2 := by
    by_cases he : bad.Nonempty
    · obtain ⟨i, hi⟩ := he
      let j : Fin 12 := ⟨(i.val + 6) % 12, by omega⟩
      have sb : bad ⊆ {i,j} := by
        intro k hk
        have hki := same k hk i hi
        simp only [mem_insert,mem_singleton,Fin.ext_iff,j]
        omega
      exact (card_le_card sb).trans (by
        have h' := card_insert_le i ({j} : Finset (Fin 12))
        simpa only [card_singleton] using h')
    · simp [not_nonempty_iff_eq_empty.mp he]
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

/-- Bound for a single rotated branch, with inactive cost included.
    y is the logarithmic height, C is repeated mass at good places. -/
theorem repeated {y C h L : ℝ} (hy : 0 ≤ y) (hh : 1/3 ≤ h) (hl : 36 ≤ L)
    (hc : 0 ≤ C) (R Y : ℝ) (hr : R ≤ 4.05) (hy' : 0.845 ≤ Y)
    (cost : Y*C ≤ R*(y/6 + 19 + 2*L + 4*h) + 6) :
    C ≤ 0.8*y + 100 + 10*L + 20*h := by
  have h1 := mul_le_mul_of_nonneg_right hr
    (show 0 ≤ y/6 + 19 + 2*L + 4*h by linarith)
  linarith [mul_le_mul_of_nonneg_right hy' hc]

/-- Keep the mass of simple primes after removing old ranks and other losses.
    H = k h, M = retained height, S = surviving log mass, C = repeated log mass. -/
theorem remaining {h L H M S C : ℝ} (hh : 1/3 ≤ h) (hl : 36 ≤ L)
    (hk : 100000*L*h ≤ H) (hm : 5*H/6 ≤ M)
    (upper : C ≤ 0.8*M + 12*(100 + 10*L + 20*h))
    (lower : M ≤ S + C + (0.142 + 0.017)*H + 30 + 5*L + 34*h) :
    0.001*H < S := by
  have h1 := mul_le_mul_of_nonneg_left hh (show 0 ≤ L by linarith)
  have h2 := mul_le_mul_of_nonneg_right hl (show 0 ≤ h by linarith)
  linarith

#print axioms rotationCount
#print axioms repeated
#print axioms remaining
end Granville.Spectral39
