import GapNormal

/-! The remaining input consists of an approximation and an archimedean estimate.
The finite places and both alternatives from §3 are handled here. -/
noncomputable section
open NumberField Finset Polynomial
open scoped Classical
namespace FirstPrimes.HeightGap
variable {K : Type*} [Field K] [NumberField K]

def Prepared (z c y : K) (F : ℤ[X]) (m : ℤ) (d r : ℕ) (C ρ : ℝ) : Prop :=
  let k := r - d + 1
  ∃ A B : ℤ[X], A.natDegree ≤ r ∧ B.natDegree ≤ r ∧ B ≠ 0 ∧
    Nonempty (Approx F A B m r (r+k)) ∧ CoeffBounds m F A B d r C ρ ∧
    AtInfinity (candidate c y z A B) (4*(m:K)) z (E d r (bits r) C ρ) r d k

theorem prepared_gap {z c y : K} {F : ℤ[X]} {m : ℤ} {d : ℕ} {C ρ : ℝ}
    (hz : z ≠ 0) (hd : 2 ≤ d) (hf : F.natDegree ≤ d) (ho : HasOddRoot F)
    (hm : F.coeff 0 = m) (hc : c^2 = (m:K)) (hc' : c ≠ 0) (hy : y^2 = ev z F)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (data : 0 < gap z → Prepared z c y F m d (radius d (gap z)) C ρ) :
    height z * gap z ^ 2 ≤ d * (3*(1+C)+ρ) := by
  apply height_gap hz hd hC hρ
  intro hg
  let r := radius d (gap z)
  let k := r-d+1
  have hr : d ≤ r := by
    have h := (radius_bounds hd hg).1
    change (d:ℝ) ≤ (2*(r:ℝ)-d+1)*gap z at h
    have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
    by_contra! hn
    have hn' : (r:ℝ) < d := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_right (gap_le z) (show 0 ≤ (d:ℝ)+1 by positivity)]
  have hk : (k:ℝ) = (r:ℝ)-d+1 := by
    unfold k
    rw [Nat.cast_add, Nat.cast_sub hr, Nat.cast_one]
  obtain ⟨A,B,hA,hB,hB',⟨p⟩,bounds,hi⟩ := data hg
  have hq : 4*(m:K) ≠ 0 := by rw [← hc]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hc')
  have hn := relation_ne_zero (m := m) (A := A) ho hB'
  have hl : ((relation m F A B).leadingCoeff:K) ≠ 0 :=
    Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn)
  obtain ⟨a,ha⟩ := normalized hz hq hi (finite_ordinary p hm hf hA hB hc hc' hy)
  refine ⟨_, _, candidate c y z A B, a, hq, hl, ?_, fun b he => local_exact hz hρ hc hy ho hB' bounds he⟩
  intro b hb v
  have h := ha b hb v
  have hs : (r:ℝ)+k = 2*(r:ℝ)-d+1 := by linarith
  rw [hs,hk] at h
  exact h

end FirstPrimes.HeightGap
end
