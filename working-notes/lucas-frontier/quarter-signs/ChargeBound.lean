import Granville
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import OAI.NumberTheory.Transcendence.Arith.Place.Product

open NumberField OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian OAI.NumberTheory.Transcendence.Arith
noncomputable section
namespace Granville
theorem charge_le_disc (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] :
    charge F K ≤ normalizedLogDiscriminant K := by
  have hf : Function.HasFiniteSupport (fun v : Place K => v.weight * ram v) :=
    finiteSupport_ram.mul_right _
  have h := ram_sum_le (K := K)
  rw [Place.finsum_split hf, Finset.sum_eq_zero (fun _ _ => mul_zero _), zero_add] at h
  apply le_trans _ h
  let f := fun v : FinPlace K =>
    ((v.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log v.asIdeal.absNorm *
      (Module.finrank ℚ K : ℝ)⁻¹
  rw [charge, div_eq_mul_inv, finsum_mul]
  by_cases fs : Function.HasFiniteSupport f
  · have ht : Function.HasFiniteSupport (fun v : FinPlace K => v.place.weight * ram v.place) :=
      hf.preimage (show Function.Injective (fun v : FinPlace K => v.place) from
        fun _ _ h => Place.fin.inj h).injOn
    refine finsum_le_finsum fs ht ?_
    intro (v : FinPlace K)
    have dv : v.asIdeal.ramificationIdx (𝓞 F) ∣ v.e :=
      Ideal.ramificationIdx_above_dvd (R := ℤ) (v.asIdeal.under (𝓞 F)) v.asIdeal
    have he : (v.asIdeal.ramificationIdx (𝓞 F):ℝ) - 1 ≤ (↑(v.e - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub v.e_pos,Nat.cast_one]
      exact sub_le_sub_right (Nat.cast_le.mpr (Nat.le_of_dvd v.e_pos dv)) 1
    change _ ≤ v.place.weight * (((v.e-1 : ℕ):ℝ) * step v.place)
    rw [mul_left_comm v.place.weight,weight_mul_step, div_eq_mul_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (Real.log_nonneg
      (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le))) (by positivity)
  change ∑ᶠ v, f v ≤ _
  rw [finsum_of_not_hasFiniteSupport fs]
  exact finsum_nonneg (fun v => mul_nonneg (Place.weight_pos _).le (ram_nonneg _))
theorem charge_rat (K : Type) [Field K] [NumberField K] :
    charge ℚ K ≤ normalizedLogDiscriminant K := charge_le_disc ℚ K
#print axioms charge_le_disc
#print axioms charge_rat
end Granville
