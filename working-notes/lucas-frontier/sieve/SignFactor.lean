import SplitArithmetic

/-! A common archimedean estimate for the sum and difference splittings.
Only the sign relative to the central radical is needed. This sign is
uniform even when the central radical changes sign across real places.
Ian Doxsee used Astra 6.3 extensively. -/
namespace LatticeTrace
variable {F A : Type} [CommRing F] [CommRing A] {n : ℕ}
variable (E : Extension F A) {p : PowerBasis ℤ F} (D : LatticeReal.Places p)

theorem factor_sign {a w : F} {u Z : A} {q : ℤ}
    (hn : 0 < n) (hu : u^2 = (q:A)) (hz : Z^n=1)
    (ha : E.i a = E.i w+u*(Z+E.bar Z) ∨ E.i a = E.i w+u*(Z-E.bar Z))
    (ext : ∀ j, ∃ τ : A →+* ℂ, ∀ x, τ (E.i x) = (D.σ j x : ℂ))
    (j : Fin p.dim) (bound : 4*|(q:ℝ)| < (D.σ j w)^2) : 0 < D.σ j a * D.σ j w := by
  obtain ⟨τ,hτ⟩ := ext j
  have sq : ‖τ u‖^2 = |(q:ℝ)| := by
    rw [← norm_pow,← map_pow,hu,map_intCast,
      show (q:ℂ) = ((q:ℝ):ℂ) by simp,Complex.norm_real,Real.norm_eq_abs]
  have z : ‖τ Z‖ = 1 := abs_one (by rw [← map_pow,hz,map_one]) hn
  have z' : ‖τ (E.bar Z)‖ = 1 := abs_one
    (by rw [← map_pow,← map_pow,hz,map_one,map_one]) hn
  have est : |D.σ j a - D.σ j w| ≤ ‖τ u‖*2 := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,← hτ,← hτ]
    rcases ha with eq|eq
    · rw [eq,map_add,map_mul,map_add,add_sub_cancel_left,norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by rw [z,z']; norm_num))
        (norm_nonneg _)
    · rw [eq,map_add,map_mul,map_sub,add_sub_cancel_left,norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by rw [z,z']; norm_num))
        (norm_nonneg _)
  have sqest := pow_le_pow_left₀ (abs_nonneg _) est 2
  rw [sq_abs,mul_pow,sq] at sqest
  nlinarith [sq_nonneg (D.σ j a)]

#print axioms factor_sign
end LatticeTrace
