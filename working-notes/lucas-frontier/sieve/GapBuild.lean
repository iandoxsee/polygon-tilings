import GapScale

/-! From the finite quadratic estimate to the desired auxiliary polynomials. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace FirstPrimes.HeightGap

variable {r d : ℕ} {C ρ : ℝ} {F A B : ℤ[X]} {m : ℤ}

def Mbits (d r : ℕ) (C ρ : ℝ) := ell d r (bits r) C ρ

def EnergyInput (F : ℤ[X]) (m : ℤ) (d r : ℕ) (C ρ : ℝ) : Prop :=
  Controls (radical F m (r+(r-d+1))) r (r-d) (Mbits d r C ρ) (cost C ρ) (d+bits r)

structure Built (F A B : ℤ[X]) (m : ℤ) (d r : ℕ) (C ρ : ℝ) : Prop where
  degA : A.natDegree ≤ r
  degB : B.natDegree ≤ r
  neB : B ≠ 0
  order : Nonempty (Approx F A B m r (r+(r-d+1)))
  wa : weightedSize A r (2^ρ) ≤ 2^(Mbits d r C ρ + bits r + (d:ℝ)/2)
  wb : weightedSize B r (2^ρ) ≤ 2^(Mbits d r C ρ + bits r)

theorem q_cost (hm : |(m:ℝ)| = 2^(2*C)) (ρ : ℝ) :
    |((4*m:ℤ):ℝ)| * (2:ℝ)^ρ = 2^(cost C ρ) := by
  rw [Int.cast_mul,abs_mul,hm,cost,Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_add (by norm_num : (0:ℝ)<2)]
  norm_num

theorem build_aux (hd : d ≤ r) (hc : 0 ≤ C) (hp : 0 ≤ ρ)
    (hm : |(m:ℝ)| = 2^(2*C)) (he : EnergyInput F m d r C ρ) :
    ∃ A B : ℤ[X], Built F A B m d r C ρ := by
  let G := radical F m (r+(r-d+1))
  let M := Mbits d r C ρ
  have hq : 4*m ≠ 0 := by
    have hpos : 0 < |(m:ℝ)| := by rw [hm];positivity
    exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mp (abs_pos.mp hpos))
  obtain ⟨V,hne,hsmall,hvan⟩ := choose_V hd hc hp he
  have hA := energy_l1 (he V hsmall)
  have hB := small_l1 hsmall
  refine ⟨resynthesize (G*V) r (4*m),resynthesize V r (4*m),
    synth_degree _ _ _,synth_degree _ _ _,synth_ne hq hsmall.1 hne,
    synth_approx F m hsmall.1 hvan,?_,?_⟩
  · rw [synth_weighted (M := M) _ (q_cost hm ρ), add_assoc,
      Real.rpow_add (by norm_num : (0:ℝ)<2) (Mbits d r C ρ)]
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  · rw [synth_weighted (M := M) _ (q_cost hm ρ),
      Real.rpow_add (by norm_num : (0:ℝ)<2) (Mbits d r C ρ)]
    exact mul_le_mul_of_nonneg_left hB (by positivity)

theorem Built.bounds (h : Built F A B m d r C ρ) (hp : 0 ≤ ρ)
    (hm : |(m:ℝ)| = 2^(2*C)) (hf : size F ≤ 2^(2*C+d+d*ρ)) : CoeffBounds m F A B d r C ρ := by
  have hr := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hp
  exact ⟨hm.le,hf,(weighted_dom h.degA hr).trans h.wa,(weighted_dom h.degB hr).trans h.wb⟩

end FirstPrimes.HeightGap
end
