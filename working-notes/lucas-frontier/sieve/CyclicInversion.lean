import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.CharP.Two

/-! Cyclic inversion in characteristic two.

Represent a row on the cyclic group of order N by a polynomial modulo
X^N - 1. Inversion is substitution X ↦ X^(N-1). A Frobenius conjugacy
of the two characters on the odd part acts on coefficients alone.
Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.CyclicInversion
open Polynomial

variable {K : Type*} [Field K]

/-- The local multiplicity step works over any field. -/
theorem half {f g : K[X]} {m : ℕ} (hg : g ≠ 0)
    (eq : g.rootMultiplicity 1 = f.rootMultiplicity 1)
    (dvd : (X - 1)^(2*m) ∣ f*g) : (X-1)^m ∣ f := by
  by_cases hf : f = 0
  · rw [hf]; exact dvd_zero _
  have h : 2*m ≤ (f*g).rootMultiplicity 1 :=
    (le_rootMultiplicity_iff (mul_ne_zero hf hg)).mpr (by simpa using dvd)
  rw [rootMultiplicity_mul (mul_ne_zero hf hg),eq] at h
  simpa using (le_rootMultiplicity_iff hf (a := 1) (n := m)).mp (by omega)

private theorem multiplicity_power (p : K[X]) (hp : p ≠ 0)
    (hm : p.rootMultiplicity 1 = 1) (m : ℕ) :
    (p^m).rootMultiplicity 1 = m := by
  induction m with
  | zero => simp [rootMultiplicity_eq_zero (show ¬(1 : K[X]).IsRoot 1 by simp)]
  | succ m ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih,hm]

/-- When d does not vanish in the field, substitution X ↦ X^d preserves
the order of vanishing at one, including the nonvanishing case. -/
theorem substitute (f : K[X]) (hf : f ≠ 0) {d : ℕ} (hd : (d : K) ≠ 0) :
    f.comp (X^d) ≠ 0 ∧ (f.comp (X^d)).rootMultiplicity 1 = f.rootMultiplicity 1 := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => hd (by rw [h,Nat.cast_zero]))
  have hp := X_pow_sub_C_ne_zero hd0 (1:K)
  have hm : (X^d-C (1:K)).rootMultiplicity 1 = 1 := by
    have lo : 0 < (X^d-C (1:K)).rootMultiplicity 1 :=
      (rootMultiplicity_pos hp).mpr (by simp [IsRoot])
    have hi : ¬ 1 < (X^d-C (1:K)).rootMultiplicity 1 := by
      intro h
      have bad := ((one_lt_rootMultiplicity_iff_isRoot hp).mp h).2
      simp [IsRoot,derivative_X_pow,hd] at bad
    omega
  obtain ⟨q,he,hq⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf 1
  have nq : ¬(q.comp (X^d)).IsRoot 1 := by
    rw [isRoot_comp,eval_pow,eval_X,one_pow,← dvd_iff_isRoot]
    exact hq
  have hq0 : q.comp (X^d) ≠ 0 := fun h => nq (by rw [h]; simp [IsRoot])
  have eq : f.comp (X^d) = (X^d-C (1:K))^f.rootMultiplicity 1 * q.comp (X^d) := by
    conv_lhs => rw [he,mul_comp,pow_comp,sub_comp,X_comp,C_comp]
  rw [eq]
  have hn := mul_ne_zero (pow_ne_zero (f.rootMultiplicity 1) hp) hq0
  exact ⟨hn,by rw [rootMultiplicity_mul hn,rootMultiplicity_eq_zero nq,
    multiplicity_power _ hp hm,add_zero]⟩

variable [CharP K 2]

/-- The cyclic inverse of a coefficient conjugate has the same local
multiplicity. The exponent a+1 keeps the case N=1 separate. -/
theorem inverse (f : K[X]) (hf : f ≠ 0) (φ : K →+* K) (a : ℕ) :
    (f.map φ).comp (X^(2^(a+1)-1 : ℕ)) ≠ 0 ∧
    ((f.map φ).comp (X^(2^(a+1)-1 : ℕ))).rootMultiplicity 1 = f.rootMultiplicity 1 := by
  have hd : ((2^(a+1)-1 : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_sub (Nat.two_pow_pos _),Nat.cast_pow,Nat.cast_ofNat,
      CharTwo.two_eq_zero,zero_pow (Nat.succ_ne_zero a),Nat.cast_one,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have h := substitute (f.map φ) ((Polynomial.map_ne_zero_iff φ.injective).mpr hf) hd
  have e := eq_rootMultiplicity_map (p := f) φ.injective 1
  rw [map_one] at e
  exact ⟨h.1,h.2.trans e.symm⟩

/-- Multiplication by the half-turn fixes the row in the cyclic
quotient. This formulation accepts the actual product of the two
polynomials with the inverted argument in the second polynomial. -/
theorem half_turn (f : K[X]) (φ : K →+* K) (a : ℕ)
    (prod : X^(2^(a+1)) - 1 ∣ f * (f.map φ).comp (X^(2^(a+1)-1 : ℕ))) :
    X^(2^(a+1)) - 1 ∣ f * (X^(2^a)-1) := by
  by_cases hf : f = 0
  · rw [hf,zero_mul]; exact dvd_zero _
  have h (n : ℕ) : (X:K[X]) ^ (2^n) - 1 = (X-1) ^ (2^n) := by
    rw [sub_pow_char_pow X 1 n,one_pow]
  rw [h] at prod
  rw [h,h a,pow_succ,mul_comm (2^a),two_mul,pow_add]
  have h' := inverse f hf φ a
  apply mul_dvd_mul _ (dvd_refl _)
  apply half h'.1 h'.2
  rw [mul_comm 2,← pow_succ]
  exact prod

omit [CharP K 2] in
/-- If the 2-part is trivial, the polynomial must vanish at one. -/
theorem trivial_part (f : K[X]) (φ : K →+* K)
    (prod : (X-1) ∣ f * (f.map φ).comp (X^0)) : (X-1) ∣ f := by
  have h (p : K[X]) : X-1 ∣ p ↔ p.eval 1 = 0 := by
    simpa only [map_one,IsRoot] using (dvd_iff_isRoot (p := p) (a := (1:K)))
  rw [h,eval_mul,eval_comp,eval_pow,pow_zero] at prod
  rw [h]
  have he : (f.map φ).eval 1 = φ (f.eval 1) := by
    exact eval_one_map φ f
  rw [he] at prod
  exact (mul_eq_zero.mp prod).elim id (fun e => φ.injective (e.trans (map_zero φ).symm))

omit [CharP K 2] in
/-- The modular inversion hypothesis on the odd quotient gives the
required field identity at every root of its order. -/
theorem root_inverse (z : K) (u t : ℕ) (hu : 0 < u) (hz : z^u = 1)
    (hd : u ∣ 2^t + 1) : z^(2^t) = z⁻¹ := by
  have hn : z ≠ 0 := by
    intro he
    rw [he,zero_pow hu.ne'] at hz
    exact zero_ne_one hz
  obtain ⟨k,hk⟩ := hd
  apply mul_right_cancel₀ hn
  rw [inv_mul_cancel₀ hn,← pow_succ,hk,pow_mul,hz,one_pow]

/-- The odd-part character values are z^j, and the slices T j are
fixed by coefficient Frobenius, as is the case for binary rows. -/
theorem inverse_character (f : K[X]) (z : K) (t a : ℕ)
    (hz : z^(2^t) = z⁻¹) (T : ℕ → K[X]) (s : Finset ℕ)
    (hT : ∀ j ∈ s, ∀ i, (T j).coeff i = 0 ∨ (T j).coeff i = 1)
    (hf : f = ∑ j ∈ s, C (z^j) * T j)
    (prod : X^(2^(a+1)) - 1 ∣ f *
      (∑ j ∈ s, C (z⁻¹^j) * T j).comp (X^(2^(a+1)-1 : ℕ))) :
    X^(2^(a+1)) - 1 ∣ f * (X^(2^a)-1) := by
  have h : f.map (iterateFrobenius K 2 t) = ∑ j ∈ s, C (z⁻¹^j) * T j := by
    rw [hf,Polynomial.map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have fixed : (T j).map (iterateFrobenius K 2 t) = T j := by
      ext i
      rw [coeff_map]
      rcases hT j hj i with he|he
      · rw [he,map_zero]
      · rw [he,map_one]
    rw [Polynomial.map_mul, fixed, map_C, map_pow, iterateFrobenius_def,hz]
  apply half_turn f (iterateFrobenius K 2 t)
  rw [h]
  exact prod

#print axioms half
#print axioms substitute
#print axioms inverse
#print axioms half_turn
#print axioms trivial_part
#print axioms root_inverse
#print axioms inverse_character

end FirstPrimes.CyclicInversion
