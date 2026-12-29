import PadeHeight

/-! Concrete integer polynomials and their evaluation theorem. -/
namespace FirstPrimes.PadeDet
open Polynomial Finset
noncomputable section

def integerize (a b : ℕ) (P : ℚ[X]) : ℤ[X] :=
  ∑ j ∈ range (P.natDegree+1), C (((multiplier a b:ℚ)*P.coeff j).num) * X^j

def ZA (a b : ℕ) := integerize a b (A a b)
def ZB (a b : ℕ) := integerize a b (B a b)
abbrev castPoly := Polynomial.map (Int.castRingHom ℚ)

theorem integerize_coeff (a b j : ℕ) (P : ℚ[X]) :
    (integerize a b P).coeff j = ((multiplier a b:ℚ)*P.coeff j).num := by
  rw [integerize,finset_sum_coeff]
  simp only [coeff_C_mul_X_pow,sum_ite_eq,mem_range,Nat.lt_succ_iff]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)]
    simp

theorem integerize_degree (a b : ℕ) (P : ℚ[X]) :
    (integerize a b P).natDegree ≤ P.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [integerize_coeff,coeff_eq_zero_of_natDegree_lt hj]
  simp

theorem integerize_map (a b : ℕ) (P : ℚ[X])
    (whole : ∀ j, Whole ((multiplier a b:ℚ)*P.coeff j)) :
    castPoly (integerize a b P) = C (multiplier a b:ℚ)*P := by
  ext j
  obtain ⟨z,hz⟩ := whole j
  rw [castPoly,coeff_map,integerize_coeff,coeff_C_mul,← hz,Rat.num_intCast]
  rfl

theorem cast_ZA (a b : ℕ) :
    castPoly (ZA a b) = C (multiplier a b:ℚ)*A a b :=
  integerize_map _ _ _ (A_int _ _)

theorem cast_ZB (a b : ℕ) :
    castPoly (ZB a b) = C (multiplier a b:ℚ)*B a b :=
  integerize_map _ _ _ (B_int _ _)

theorem integer_degree (a b : ℕ) :
    (ZA a b).natDegree ≤ a ∧ (ZB a b).natDegree ≤ b :=
  ⟨(integerize_degree _ _ _).trans (A_degree _ _),
   (integerize_degree _ _ _).trans (B_degree _ _)⟩

theorem integer_height (a b : ℕ) (hab : b ≤ a) (j : ℕ) :
    |(ZA a b).coeff j| ≤ (4:ℤ)^(a+b)*(a+b).factorial ∧
    |(ZB a b).coeff j| ≤ (4:ℤ)^(a+b)*(a+b).factorial := by
  obtain ⟨u,v,hu,hv,ha,hb⟩ := integer_pair _ _ j hab
  rw [ZA,ZB,integerize_coeff,integerize_coeff,← hu,← hv,Rat.num_intCast,Rat.num_intCast]
  exact ⟨ha,hb⟩

theorem integer_constant (a b : ℕ) : (ZB a b).coeff 0 = (multiplier a b:ℤ) := by
  rw [ZB,integerize_coeff,B_zero,mul_one]
  simp

def residual (a b N : ℕ) := castPoly (ZA a b) - castPoly (ZB a b)*G N
theorem residual_coeff (a b N i : ℕ) : (residual a b N).coeff i =
    (multiplier a b:ℚ)*(A a b - B a b * G N).coeff i := by
  rw [residual,cast_ZA,cast_ZB,mul_assoc,← mul_sub,coeff_C_mul]

/-- Uniformly in the truncation length, the first unmatched coefficient of
the actual integer pair is exactly a+b+1. -/
theorem integer_order (a b N : ℕ) (hab : b ≤ a) (hn : a+b+1 ≤ N) :
    (∀ i < a+b+1, (residual a b N).coeff i = 0) ∧
    (residual a b N).coeff (a+b+1) ≠ 0 := by
  constructor
  · intro i hi
    rw [residual_coeff,matched _ _ _ hab _ (by omega) (by omega),mul_zero]
  · rw [residual_coeff]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (multiplier_pos _ _).ne') (exact_order _ _ _ hn)

section Extension
variable {K : Type*} [Field K] [CharZero K]

theorem unscale (a b : ℕ) (x y : K)
    (eq : (ZA a b).eval₂ (Int.castRingHom K) x = y*(ZB a b).eval₂ (Int.castRingHom K) x) :
    (A a b).eval₂ (Rat.castHom K) x = y*(B a b).eval₂ (Rat.castHom K) x := by
  have e : (Rat.castHom K).comp (Int.castRingHom ℚ) = Int.castRingHom K := by
    ext z
    simp
  rw [← e,← eval₂_map,← eval₂_map] at eq
  change (castPoly (ZA a b)).eval₂ _ _ = y*(castPoly (ZB a b)).eval₂ _ _ at eq
  rw [cast_ZA,cast_ZB,eval₂_mul,eval₂_C,eval₂_mul,eval₂_C,mul_left_comm y] at eq
  have nz : (Rat.castHom K) (multiplier a b:ℚ) ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr (multiplier_pos _ _).ne'
  exact mul_left_cancel₀ nz eq

/-- No characteristic-zero field admits a common value for adjacent
integer Padé pairs at x ≠ 0. Simultaneous vanishing is included. -/
theorem integer_adjacent (a b : ℕ) (hab : b ≤ a) (x y : K) (hx : x ≠ 0)
    (hi : (ZA (a+1) (b+1)).eval₂ (Int.castRingHom K) x =
      y*(ZB (a+1) (b+1)).eval₂ (Int.castRingHom K) x)
    (lo : (ZA a b).eval₂ (Int.castRingHom K) x = y*(ZB a b).eval₂ (Int.castRingHom K) x) :
    False :=
  adjacent _ Rat.cast_injective x y hx a b hab (unscale _ _ _ _ hi) (unscale _ _ _ _ lo)

end Extension
end
end FirstPrimes.PadeDet
#print axioms FirstPrimes.PadeDet.integer_degree
#print axioms FirstPrimes.PadeDet.integer_height
#print axioms FirstPrimes.PadeDet.integer_constant
#print axioms FirstPrimes.PadeDet.integer_order
#print axioms FirstPrimes.PadeDet.integer_adjacent
