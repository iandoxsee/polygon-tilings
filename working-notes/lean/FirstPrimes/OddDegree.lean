import FirstPrimes.Denominators

/-! §7. Earlier even terms are allowed in both factors. -/
namespace FirstPrimes.Series
open PowerSeries
noncomputable section

/-- Multiplication by a series in x² with constant term one
preserves the first nonzero odd coefficient. -/
theorem even_factor (u v : PowerSeries (ZMod 2)) (k : ℕ)
    (hu : constantCoeff u = 1) (even : ∀ j, coeff (2*j+1) u = 0)
    (low : ∀ i, i < k → coeff (2*i+1) v = 0) :
    coeff (2*k+1) (u*v) = coeff (2*k+1) v := by
  rw [coeff_mul, Finset.sum_eq_single (0, 2*k+1)]
  · simp only [coeff_zero_eq_constantCoeff_apply, hu, one_mul]
  · intro p hp ne
    have he := Finset.mem_antidiagonal.mp hp
    by_cases ho : p.1 % 2 = 1
    · have h : coeff p.1 u = 0 := by
        have h := even (p.1/2)
        rwa [show 2*(p.1/2)+1 = p.1 by omega] at h
      rw [h,zero_mul]
    · have h0 : 0 < p.1 := by
        by_contra hn
        exact ne (Prod.ext (by omega) (by omega))
      have h : coeff p.2 v = 0 := by
        have h := low (p.2/2) (by omega)
        rwa [show 2*(p.2/2)+1 = p.2 by omega] at h
      rw [h,mul_zero]
  · intro hn
    exact (hn (Finset.mem_antidiagonal.mpr (by simp))).elim

/-- If the reduction of the radicand has a square factor, remove it
before testing the first odd degree. No conditions on earlier even degrees. -/
theorem unbounded_of_first_odd (y : PowerSeries ℤ) (k : ℕ)
    (s v : PowerSeries (ZMod 2)) (fac : red y = s^2*v)
    (hs : constantCoeff s = 1)
    (low : ∀ i, i < k → coeff (2*i+1) v = 0)
    (lead : coeff (2*k+1) v ≠ 0)
    (w : PowerSeries ℚ) (hw : w^2 = PowerSeries.map (Int.castRingHom ℚ) y) :
    ¬ Bounded w := by
  apply unbounded y k _ w hw
  have hn : coeff (2*k+1) (red y) ≠ 0 := by
    rw [fac,even_factor _ _ k (by rw [map_pow,hs,one_pow]) (odd_coeff_sq s) low]
    exact lead
  unfold red at hn
  rw [coeff_map, Int.coe_castRingHom, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at hn
  exact hn

end
end FirstPrimes.Series
