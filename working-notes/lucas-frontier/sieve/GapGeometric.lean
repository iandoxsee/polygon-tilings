import GapTheorem

/-! Direct application to geometric sums of arbitrary length. -/
noncomputable section
open NumberField Polynomial Finset
open scoped Classical
namespace FirstPrimes.HeightGap

def geometric (n : ℕ) : ℤ[X] := ∑ i ∈ range n, X^i

theorem geometric_eval {K : Type*} [Field K] (z : K) (n : ℕ) :
    ev z (geometric n) = ∑ i ∈ range n, z^i := by
  simp only [ev,geometric,eval₂_finset_sum,eval₂_pow,eval₂_X]

theorem geometric_constant {n : ℕ} (hn : 0 < n) : (geometric n).coeff 0 = 1 := by
  have h := geom_sum_mul (X:ℤ[X]) n
  have h' := congrArg (eval (0:ℤ)) h
  change eval 0 (geometric n * (X-1)) = eval 0 (X^n-1:ℤ[X]) at h'
  rw [coeff_zero_eq_eval_zero]
  simp [eval_mul,eval_sub,eval_pow,zero_pow hn.ne'] at h'
  exact h'

theorem geometric_degree {n : ℕ} (hn : 0 < n) : (geometric n).natDegree = n-1 := by
  have he : geometric n * (X-C 1) = X^n-C (1:ℤ) := by
    rw [map_one];exact geom_sum_mul X n
  have hp : geometric n ≠ 0 := left_ne_zero_of_mul (he.trans_ne (X_pow_sub_C_ne_zero hn _))
  have hd := congrArg natDegree he
  rw [natDegree_mul hp (X_sub_C_ne_zero _),natDegree_X_sub_C,natDegree_X_pow_sub_C] at hd
  omega

theorem geometric_odd {n : ℕ} (hn : 2 ≤ n) : HasOddRoot (geometric n) := by
  let P := (geometric n).map (Int.castRingHom ℂ)
  have hs : P.Separable := by
    have h₀ : P*(X-1) = X^n-C (1:ℂ) := by
      simp only [P,geometric,Polynomial.map_sum,Polynomial.map_pow,Polynomial.map_X,map_one]
      exact geom_sum_mul X n
    apply Polynomial.Separable.of_mul_left (g := X-1)
    rw [h₀]
    exact separable_X_pow_sub_C _ (by exact_mod_cast (show n ≠ 0 by omega)) one_ne_zero
  have hd : 0 < P.natDegree := by
    unfold P
    rw [natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)),geometric_degree (by omega)]
    omega
  have hp : P ≠ 0 := by intro h;rw [h,natDegree_zero] at hd;omega
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.mp hd).ne'
  have h₁ := (rootMultiplicity_pos hp).mpr hx
  have h₂ := rootMultiplicity_le_one_of_separable hs x
  exact ⟨x,show Odd (rootMultiplicity x P) from ⟨0,by omega⟩⟩

theorem geometric_unit {n : ℕ} (hn : 0 < n) (x : ℂ) (hx : ev x (geometric n) = 0) :
    ‖x‖ = 1 := by
  rw [geometric_eval] at hx
  have he := geom_sum_mul x n
  rw [hx,zero_mul] at he
  have h : x^n = 1 := sub_eq_zero.mp he.symm
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn.ne').mp
  rw [←norm_pow,h,norm_one]

variable {K : Type*} [Field K] [NumberField K] {z : K} {n : ℕ}

theorem geometric_nonsquare (hz : z ≠ 0) (hn : 2 ≤ n)
    (h : 3*((n:ℝ)-1) < height z * gap z ^ 2) :
    ¬IsSquare (∑ i ∈ range n, z^i) := by
  have hp : 0 < n := by omega
  rw [←geometric_eval]
  apply unit_circle_nonsquare hz (by rw [geometric_degree hp];omega)
    (geometric_odd hn) (geometric_constant hp) (geometric_unit hp)
  rwa [geometric_degree hp,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]

end FirstPrimes.HeightGap
end
