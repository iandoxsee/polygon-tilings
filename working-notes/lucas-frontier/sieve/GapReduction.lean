import GapArch

/-! The analytic inputs can be restricted to a finite quadratic bound and
a matching sign strictly inside the convergence disk. -/
noncomputable section
open NumberField Finset Polynomial
open scoped Classical
namespace FirstPrimes.HeightGap

theorem radius_large {d : ℕ} {η : ℝ} (hd : 2 ≤ d) (hη : 0 < η) (hu : η ≤ 1/2) :
    d ≤ radius d η ∧ d ≤ (radius d η - d + 1)*2 := by
  let r := radius d η
  let s := 2*(r:ℝ)-d+1
  have lo : (d:ℝ) ≤ s*η := (radius_bounds hd hη).1
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hs : 2*(d:ℝ) ≤ s := by
    by_contra! ht
    nlinarith [mul_lt_mul_of_pos_right ht hη]
  have hr : 3*d ≤ 2*r+1 := by
    unfold s at hs
    exact_mod_cast (show 3*(d:ℝ) ≤ 2*r+1 by linarith)
  change d ≤ r ∧ d ≤ (r-d+1)*2
  omega

variable {K : Type*} [Field K] [NumberField K] {z c y : K}
variable {F : ℤ[X]} {m : ℤ} {d : ℕ} {C ρ : ℝ}

theorem reduced_gap
    (hz : z ≠ 0) (hd : 2 ≤ d) (hf : F.natDegree ≤ d) (ho : HasOddRoot F)
    (hm : F.coeff 0 = m) (hc : c^2 = (m:K)) (hy : y^2 = ev z F)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hM : |(m:ℝ)| = 2^(2*C)) (hF : weightedSize F d (2^ρ) ≤ 2^(2*C+d+d*ρ))
    (energy : 0 < gap z → EnergyInput F m d (radius d (gap z)) C ρ)
    (inside : 0 < gap z → ∀ A B, Built F A B m d (radius d (gap z)) C ρ →
      Inner z y c A B d (radius d (gap z)) C ρ) :
    height z * gap z ^ 2 ≤ d * (3*(1+C)+ρ) := by
  have hc' : c ≠ 0 := by
    intro he
    have hm' : m ≠ 0 := Int.cast_ne_zero.mp (abs_pos.mp (by rw [hM];positivity : 0 < |(m:ℝ)|))
    apply (show (m:K) ≠ 0 from Int.cast_ne_zero.mpr hm')
    rw [←hc,he];norm_num
  apply prepared_gap hz hd hf ho hm hc hc' hy hC hρ
  intro hg
  obtain ⟨hr,hk⟩ := radius_large hd hg (gap_le z)
  obtain ⟨A,B,hb⟩ := build_aux hr hC hρ hM (energy hg)
  exact ⟨A,B,hb.degA,hb.degB,hb.neB,hb.order,
    hb.bounds hρ hM ((weighted_dom hf (Real.one_le_rpow (by norm_num) hρ)).trans hF),
    archimedean hb hM hc hy hf hF hρ hr hk (inside hg A B hb)⟩

end FirstPrimes.HeightGap
end
