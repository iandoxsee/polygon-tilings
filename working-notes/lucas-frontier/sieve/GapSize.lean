import GapRoot

/-! Integer polynomial coefficient bounds and the odd-multiplicity obstruction. -/
noncomputable section
open NumberField Finset Polynomial
open scoped Classical
namespace FirstPrimes.HeightGap

theorem size_nonneg (P : ℤ[X]) : 0 ≤ size P :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem size_pos {P : ℤ[X]} (hp : P ≠ 0) : 0 < size P :=
  lt_of_lt_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp))) (lead_le_size P)

theorem size_eq (P : ℤ[X]) {k : ℕ} (hd : P.natDegree ≤ k) :
    size P = ∑ i ∈ range (k+1), |(P.coeff i:ℝ)| := by
  apply Finset.sum_subset (range_mono (Nat.succ_le_succ hd))
  intro i _ hi
  simp only [mem_range] at hi
  simp [coeff_eq_zero_of_natDegree_lt (show P.natDegree < i by omega)]

theorem size_add (P Q : ℤ[X]) : size (P+Q) ≤ size P + size Q := by
  rw [size_eq _ (natDegree_add_le P Q), size_eq _ (le_max_left P.natDegree Q.natDegree),
    size_eq _ (le_max_right P.natDegree Q.natDegree), ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [coeff_add,Int.cast_add]
  exact abs_add_le _ _

theorem size_sub (P Q : ℤ[X]) : size (P-Q) ≤ size P + size Q := by
  rw [sub_eq_add_neg]
  have h : size (-Q) = size Q := by simp [size]
  exact (size_add P (-Q)).trans_eq (by rw [h])

theorem size_sum (n : ℕ) (f : ℕ → ℤ[X]) :
    size (∑ i ∈ range n, f i) ≤ ∑ i ∈ range n, size (f i) := by
  induction n with
  | zero => simp [size]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (size_add _ _).trans (add_le_add ih le_rfl)

theorem size_C_mul (a : ℤ) (P : ℤ[X]) : size (C a * P) = |(a:ℝ)| * size P := by
  have hd : (C a * P).natDegree ≤ P.natDegree :=
    natDegree_C_mul_le a P
  rw [size_eq _ hd]
  simp only [size, coeff_C_mul, Int.cast_mul, abs_mul, Finset.mul_sum]

theorem size_mul_X_pow (P : ℤ[X]) (n : ℕ) : size (P*X^n) = size P := by
  by_cases hp : P = 0
  · simp [hp]
  unfold size
  rw [natDegree_mul_X_pow n hp,show P.natDegree+n+1=n+(P.natDegree+1) by omega,
      sum_range_add]
  have he : (∑ i ∈ range n, |((P * X ^ n).coeff i:ℝ)|) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [coeff_mul_X_pow',not_le.mpr (mem_range.mp hi)]
  rw [he, zero_add]
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm n i,coeff_mul_X_pow]

theorem size_mul (P Q : ℤ[X]) : size (P*Q) ≤ size P * size Q := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow, Finset.sum_mul]
  apply (size_sum _ _).trans
  unfold size at *
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i _
  change size (C (P.coeff i)*X^i*Q) ≤ |(P.coeff i:ℝ)| * size Q
  rw [mul_right_comm, size_mul_X_pow, size_C_mul]

theorem size_sq (P : ℤ[X]) : size (P^2) ≤ (size P)^2 := by
  rw [sq,sq]
  exact size_mul _ _

def relation (m : ℤ) (F A B : ℤ[X]) : ℤ[X] := C m * A^2 - F*B^2

theorem size_relation (m : ℤ) (F A B : ℤ[X]) :
    size (relation m F A B) ≤ |(m:ℝ)| *(size A)^2 + size F*(size B)^2 := by
  apply (size_sub _ _).trans
  rw [size_C_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (size_sq A) (abs_nonneg _))
    ((size_mul _ _).trans (mul_le_mul_of_nonneg_left (size_sq B) (size_nonneg F)))


def HasOddRoot (F : ℤ[X]) : Prop :=
  ∃ x : ℂ, Odd (rootMultiplicity x (F.map (Int.castRingHom ℂ)))

theorem relation_ne_zero {m : ℤ} {F A B : ℤ[X]}
    (hf : HasOddRoot F) (hb : B ≠ 0) : relation m F A B ≠ 0 := by
  obtain ⟨x,k,hk⟩ := hf
  let ι := Int.castRingHom ℂ
  have hF : F.map ι ≠ 0 := by
    intro h
    change rootMultiplicity x (F.map ι) = _ at hk
    rw [h,rootMultiplicity_zero] at hk
    omega
  have hB : B.map ι ≠ 0 := by
    intro h
    apply hb
    apply Polynomial.map_injective ι (Int.cast_injective (α := ℂ))
    rw [h, Polynomial.map_zero]
  intro h
  have he := congrArg (Polynomial.map ι) (sub_eq_zero.mp h)
  simp only [Polynomial.map_mul,Polynomial.map_C,sq] at he
  have hn := mul_ne_zero hF (mul_ne_zero hB hB)
  have hl : C (ι m) * (A.map ι * A.map ι) ≠ 0 := he.symm ▸ hn
  have hA := right_ne_zero_of_mul hl
  have heq := congrArg (rootMultiplicity x) he
  rw [rootMultiplicity_mul hl, rootMultiplicity_C, rootMultiplicity_mul hA,
    rootMultiplicity_mul hn, rootMultiplicity_mul (mul_ne_zero hB hB)] at heq
  change rootMultiplicity x (F.map ι) = _ at hk
  omega

variable {K : Type*} [Field K]

def candidate (c y z : K) (A B : ℤ[X]) (b : Bool) : K :=
  c*A.eval₂ (Int.castRingHom K) z -
    (if b then y else -y)*B.eval₂ (Int.castRingHom K) z

theorem relation_root {m : ℤ} {F A B : ℤ[X]} {c y z : K} {b : Bool}
    (hc : c^2 = (m:K)) (hy : y^2 = F.eval₂ (Int.castRingHom K) z)
    (hz : candidate c y z A B b = 0) :
    (relation m F A B).eval₂ (Int.castRingHom K) z = 0 := by
  simp only [relation,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_C,Int.coe_castRingHom]
  rw [←hc, ←hy, ←mul_pow, ←mul_pow, sub_eq_zero.mp hz]
  cases b <;> simp

end FirstPrimes.HeightGap
end
