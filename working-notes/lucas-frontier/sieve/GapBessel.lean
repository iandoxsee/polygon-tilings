import GapMean

/-! A polynomial modulo x^n controls the first n terms of a disk function. -/
noncomputable section
open Metric Polynomial Finset
open scoped Classical
namespace FirstPrimes.HeightGap

variable {a : ℝ} {f g : ℂ → ℂ}

def prefixMean (P : ℤ[X]) (n : ℕ) (a : ℝ) :=
  ∑ i ∈ range n, (|(P.coeff i:ℝ)| * a^i)^2

theorem prefix_shift (P : ℤ[X]) (n : ℕ) (a : ℝ) :
    prefixMean P (n+1) a = |(P.coeff 0:ℝ)|^2 + a^2 * prefixMean P.divX n a := by
  unfold prefixMean
  rw [sum_range_succ',Finset.mul_sum,add_comm, pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [coeff_divX,pow_succ]
  ring

theorem ev_shift (P : ℤ[X]) (x : ℂ) :
    ev x P = x*ev x P.divX + (P.coeff 0:ℂ) := by
  conv_lhs => rw [←P.X_mul_divX_add]
  simp only [ev,eval₂_add,eval₂_mul,eval₂_X,eval₂_C,Int.coe_castRingHom]

theorem reg_eval (P : ℤ[X]) : DiffContOnCl ℂ (fun x : ℂ => ev x P) (ball 0 a) :=
  (diff_eval P).diffContOnCl

theorem reg_tail (P : ℤ[X]) (n : ℕ) (hf : DiffContOnCl ℂ f (ball 0 a)) :
    DiffContOnCl ℂ (fun x : ℂ => ev x P + x^n*f x) (ball 0 a) :=
  ⟨(reg_eval P).1.add ((differentiableOn_id.pow n).mul hf.1),
    (reg_eval P).2.add ((continuousOn_id.pow n).mul hf.2)⟩

theorem bessel (ha : 0 < a) (hf : DiffContOnCl ℂ f (ball 0 a)) (n : ℕ) (P : ℤ[X]) :
    prefixMean P n a ≤ squareMean a (fun x => ev x P + x^n*f x) := by
  induction n generalizing P with
  | zero =>
    rw [show prefixMean P 0 a = 0 by simp [prefixMean]]
    exact mean_nonneg ha (reg_tail P 0 hf)
  | succ n ih =>
    have he : (fun x : ℂ => ev x P + x^(n+1)*f x) =
        (fun x => x*(ev x P.divX + x^n*f x) + (P.coeff 0:ℂ)) := by
      funext x
      rw [ev_shift P x,pow_succ]
      ring
    rw [he,mean_shift ha (reg_tail P.divX n hf),prefix_shift,Complex.norm_intCast]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _) (sq_nonneg _))

theorem polynomial_mean (ha : 0 < a) {n : ℕ} {P : ℤ[X]}
    (hp : ∀ i ≥ n, P.coeff i = 0) :
    squareMean a (fun x => ev x P) = prefixMean P n a := by
  induction n generalizing P with
  | zero =>
    have he : P = 0 := by ext i;rw [coeff_zero,hp i (Nat.zero_le _)]
    simp [he,squareMean,prefixMean,ev,Real.circleAverage_const]
  | succ n ih =>
    have hs : ∀ i ≥ n, P.divX.coeff i = 0 := by
      intro i hi
      rw [coeff_divX,hp _ (by omega)]
    rw [show (fun x : ℂ => ev x P) = (fun x => x*ev x P.divX + (P.coeff 0:ℂ))
      from funext (ev_shift P)]
    rw [mean_shift ha (reg_eval P.divX),prefix_shift,Complex.norm_intCast,ih hs]

end FirstPrimes.HeightGap
end
