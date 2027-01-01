import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.HeightInequality
import Mathlib.Tactic.Linarith

open NumberField Module Real Algebra
open OAI.NumberTheory.Vojta
noncomputable section
namespace Granville
variable {F I : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]

lemma det_bound (M : Matrix I I ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j, ‖M i j‖ ≤ B) :
    ‖M.det‖ ≤ ((Fintype.card I : ℝ)*B)^Fintype.card I := by
  let d := Fintype.card I
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm I, B^d := by
      apply Finset.sum_le_sum
      intro σ _
      rw [norm_mul, norm_prod]
      have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
      rw [hs,one_mul]
      exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h (σ i) i)).trans
        (by simp [d])
    _ = (d.factorial:ℝ)*B^d := by simp [Fintype.card_perm,d]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow d) (by positivity)

lemma integral_lower (b : Basis I ℚ F) (hi : ∀ i, IsIntegral ℤ (b i)) :
    |(NumberField.discr F:ℝ)| ≤ ‖algebraMap ℚ ℂ (Algebra.discr ℚ b)‖ := by
  classical
  let B := (integralBasis F).reindex ((integralBasis F).indexEquiv b)
  let M := B.toMatrix b
  have hint : IsIntegral ℤ M.det := by
    apply IsIntegral.det
    intro i j
    let x : 𝓞 F := ⟨b j,hi j⟩
    change IsIntegral ℤ (B.repr (algebraMap (𝓞 F) F x) i)
    simp only [B,Basis.repr_reindex_apply,
      integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have eq : Algebra.discr ℚ b = (r:ℚ)^2 * (NumberField.discr F:ℚ) := by
    rw [← B.toMatrix_map_vecMul b, discr_of_matrix_vecMul]
    change M.det ^ 2 * Algebra.discr ℚ B = _
    rw [← hr]
    simp [B,Basis.coe_reindex,discr_reindex,NumberField.coe_discr]
  have nz : r ≠ 0 := by
    intro hr0
    exact (discr_not_zero_of_basis ℚ b) (by rw [eq,hr0]; simp)
  rw [eq,map_mul,map_pow,norm_mul,norm_pow]
  have hr' : 1 ≤ |(r:ℝ)| := by exact_mod_cast Int.one_le_abs nz
  simpa using (le_mul_of_one_le_left (abs_nonneg (NumberField.discr F : ℝ))
    (one_le_pow₀ hr' (n:=2)))

lemma discr_bound (b : Basis I ℚ F) (hi : ∀ i, IsIntegral ℤ (b i)) {H : ℝ} (hp : 0 < H)
    (hb : ∀ (σ : F →ₐ[ℚ] ℂ) i, ‖σ (b i)‖ ≤ H) :
    normalizedLogDiscriminant F / 2 ≤ log (finrank ℚ F) + log H := by
  classical
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have hd' : (0:ℝ) < finrank ℚ F := by exact_mod_cast hd
  let e : I ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq
    ((finrank_eq_card_basis b).symm.trans (AlgHom.card ℚ F ℂ).symm)
  have h := integral_lower b hi
  rw [discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e,norm_pow] at h
  have hu : |(NumberField.discr F:ℝ)| ≤ (((finrank ℚ F:ℝ)*H)^finrank ℚ F)^2 := by
    rw [finrank_eq_card_basis b]
    exact h.trans (pow_le_pow_left₀ (norm_nonneg _) (det_bound _ hp.le (fun i j =>
      by simpa [embeddingsMatrixReindex, embeddingsMatrix] using hb (e j) i)) 2)
  have bound := log_le_log (abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero F)) hu
  rw [log_pow, log_pow, log_mul hd'.ne' hp.ne', Nat.cast_ofNat] at bound
  unfold normalizedLogDiscriminant
  rw [div_le_iff₀ (by norm_num), div_le_iff₀ hd']
  linarith

#print axioms discr_bound
end Granville

