import PowerDescent

namespace Granville
open LayerPrimitive

private lemma negative_unit (P : ℤ) (p : P ≠ 0) (n : ℕ) :
    U P (-1) (n+1) ≠ 0 ∧ 0 ≤ P * U P (-1) n * U P (-1) (n+1) := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    have h : 0 < P * U P (-1) (n+1) * U P (-1) (n+2) := by
      rw [recU]
      nlinarith only [ih.2, sq_pos_of_ne_zero (mul_ne_zero p ih.1)]
    exact ⟨fun e => (ne_of_gt h) (by rw [e,mul_zero]),h.le⟩

private lemma positive_unit (P : ℤ) (p : 2 ≤ |P|) (n : ℕ) :
    |U P 1 n| < |U P 1 (n+1)| := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    rw [recU,one_mul]
    have h := abs_sub_abs_le_abs_sub (P * U P 1 (n+1)) (U P 1 n)
    rw [abs_mul] at h
    linarith only [h,ih,mul_le_mul_of_nonneg_right p (abs_nonneg (U P 1 (n+1)))]

/-- A finite test for all admissibility conditions, including no zero terms. -/
theorem admissible_iff (P Q : ℤ) :
    Admissible P Q ↔ P ≠ 0 ∧ Q ≠ 0 ∧ Nat.Coprime P.natAbs Q.natAbs ∧
      P^2-4*Q ≠ 0 ∧ P^2 ≠ Q := by
  constructor
  · rintro ⟨p,q,c,d,h⟩
    refine ⟨p,q,Int.isCoprime_iff_nat_coprime.mp c,d,?_⟩
    intro bad
    apply h 3 (by decide)
    simp [U]
    linear_combination bad
  rintro ⟨p,q,c,d,h⟩
  have cop := Int.isCoprime_iff_nat_coprime.mpr c
  refine ⟨p,q,cop,d,?_⟩
  rintro (_|n) hn zero
  · omega
  have cp (k : ℕ) : IsCoprime (U P Q (k+1)) Q := by
    induction k with
    | zero => exact ⟨1,0,by simp [U]⟩
    | succ k ih =>
      rw [recU,IsCoprime.sub_mul_left_left_iff]
      exact cop.mul_left ih
  have unit := cp n
  rw [zero,isCoprime_zero_left,Int.isUnit_iff] at unit
  rcases unit with rfl|rfl
  · have big : 2 ≤ |P| := by
      by_contra! small
      rw [abs_lt] at small
      have : P = 1 ∨ P = -1 := by omega
      rcases this with rfl|rfl <;> norm_num at h
    have g := positive_unit P big n
    rw [zero,abs_zero] at g
    exact (not_lt_of_ge (abs_nonneg _)) g
  exact (negative_unit P p n).1 zero

instance decidableAdmissible (P Q : ℤ) : Decidable (Admissible P Q) :=
  decidable_of_iff _ (admissible_iff P Q).symm

#print axioms admissible_iff
end Granville
