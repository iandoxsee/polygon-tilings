import MovingFace
namespace Granville
open Polynomial
variable {K : Type} [Field K]

noncomputable def pulled (c : K) (u i : ℕ) : K[X] := C (c^i) * X^(u*i) - 1

/-- The top factor gives a simple zero after a separable power substitution.
    The multiplier can include any factors nonvanishing at this point. -/
theorem simpleTop (D : Finset ℕ) {m u : ℕ} (top : m ∈ D)
    (small : ∀ i ∈ D, 0 < i ∧ i ≤ m)
    {c x : K} (cx : c ≠ 0) (nx : x ≠ 0) (sep : ((u*m:ℕ):K) ≠ 0)
    (ord : ∀ i : ℕ, (c*x^u)^i=1 ↔ m ∣ i)
    {R : K[X]} (unit : eval x R ≠ 0) :
    let A := R * ∏ i ∈ D, pulled c u i
    eval x A = 0 ∧ eval x (derivative A) ≠ 0 := by
  have law (i : ℕ) : eval x (pulled c u i) = 0 ↔ m ∣ i := by
    rw [pulled,eval_sub,eval_mul,eval_one,eval_C,eval_pow,sub_eq_zero,←ord,
      mul_pow,pow_mul,eval_X]
  have zero := (law m).mpr (dvd_refl _)
  have topDer : eval x (derivative (pulled c u m)) ≠ 0 := by
    simp only [pulled,derivative_sub,derivative_one,sub_zero,derivative_mul,derivative_C,
      zero_mul,zero_add,derivative_X_pow,eval_mul,eval_C,eval_pow,eval_X]
    exact mul_ne_zero (pow_ne_zero _ cx) (mul_ne_zero sep (pow_ne_zero _ nx))
  have rest : eval x (∏ i ∈ D.erase m, pulled c u i) ≠ 0 := by
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hi
    obtain ⟨pos,le⟩ := small i h
    exact mt (law i).mp (Nat.not_dvd_of_pos_of_lt pos (lt_of_le_of_ne le ne))
  dsimp only
  rw [← Finset.mul_prod_erase D (pulled c u) top]
  simp only [derivative_mul,eval_mul,eval_add,zero,zero_mul,mul_zero,zero_add,add_zero]
  exact ⟨trivial,mul_ne_zero unit (mul_ne_zero topDer rest)⟩

#print axioms simpleTop
end Granville
