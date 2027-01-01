import MovingFace
open Polynomial
namespace Granville
variable {K : Type} [Field K]

/-- A preimage of maximal possible order supplies a simple zero even
    after the torus covering power u. G only retains simple factors. -/
theorem branchOrder (G : K[X]) (I : Finset ℕ) (m u h : ℕ)
    (top : m ∈ I) (small : ∀ i ∈ I, 0 < i ∧ i ≤ m)
    (hu : 0 < u) (hh : 0 < h)
    (cap : ∀ y : K, eval y G = 0 → 0 < orderOf y ∧ orderOf y ≤ h)
    (x : K) (nx : x ≠ 0) (ord : IsPrimitiveRoot x (u*m*h))
    (zero : eval (x^(u*m)) G = 0)
    (simpRoot : eval (x^(u*m)) (derivative G) ≠ 0)
    (sep : ((u*m:ℕ):K) ≠ 0) :
    let A := ∏ i ∈ I, G.comp (X^(u*i))
    eval x A = 0 ∧ eval x (derivative A) ≠ 0 := by
  have rest : eval x (∏ i ∈ I.erase m, G.comp (X^(u*i))) ≠ 0 := by
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    obtain ⟨ne,j⟩ := Finset.mem_erase.mp hi
    obtain ⟨ip,le⟩ := small i j
    rw [eval_comp,eval_pow,eval_X]
    intro e
    obtain ⟨ap,ah⟩ := cap _ e
    have dv : u*m*h ∣ u*i*orderOf (x^(u*i)) :=
      (ord.pow_eq_one_iff_dvd _).mp (by rw [pow_mul]; exact pow_orderOf_eq_one _)
    have lower := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hu ip) ap) dv
    exact (not_lt_of_ge lower) (lt_of_le_of_lt (Nat.mul_le_mul_left (u*i) ah)
      (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne le ne) hu) hh))
  have z : eval x (G.comp (X^(u*m))) = 0 := by simpa [eval_comp] using zero
  have d : eval x (derivative (G.comp (X^(u*m)))) ≠ 0 := by
    rw [derivative_comp,derivative_X_pow,eval_mul,eval_mul,eval_C,eval_pow,eval_X,
      eval_comp,eval_pow,eval_X]
    exact mul_ne_zero (mul_ne_zero sep (pow_ne_zero _ nx)) simpRoot
  dsimp only
  rw [← Finset.mul_prod_erase I _ top]
  simp only [eval_mul,z,zero_mul,derivative_mul,eval_add,add_zero]
  exact ⟨trivial,mul_ne_zero d rest⟩

#print axioms branchOrder
end Granville
