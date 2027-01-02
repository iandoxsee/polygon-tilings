import Signs33

namespace Granville.Budget33
open LayerPrimitive Audit27 ExceptionAudit Signs33

theorem cross {K : Type*} [CommRing K] (P Q B s : K) :
    B*(P^2-s*Q) + Q*(1+B*s) = Q+B*P^2 := by ring

theorem compare {K : Type*} [Field K] {P Q R S s : K}
    (h : P^2*(R^2-s*S) ≠ 0) :
    1 - s*(R^2*Q-P^2*S)/(P^2*(R^2-s*S)) =
    R^2*(P^2-s*Q)/(P^2*(R^2-s*S)) := by
  rw [sub_div' h]
  ring

/-- Given reciprocity and multiplicativity in the odd denominator,
a negative probe certifies an actual odd primitive valuation. -/
theorem probe {P Q B : ℤ} {n N : ℕ} (hp : Admissible P Q) (hn : 30 < n)
    (J : ℤ → ℕ → ℤ)
    (prod : ∀ a m k, Odd m → Odd k → J a (m*k) = J a m * J a k)
    (odd : Odd (clean n (last P Q n)))
    (transport : J (Q+B*P^2) N = J ((Q+B*P^2)*Q) (clean n (last P Q n)))
    (hit : J (Q+B*P^2) N = -1) : LayerPrimitive.HasWitness P Q n := by
  apply (clean_iff hp (by omega : 12<n)).mpr
  rintro ⟨a, ha⟩
  rw [ha] at odd transport
  have h := (Nat.odd_mul.mp odd).1
  rw [transport, prod _ _ _ h h] at hit
  nlinarith [sq_nonneg (J ((Q+B*P^2)*Q) a)]

/-- A common twist gives a square ratio, including for negative factors. -/
theorem quotient {K : Type*} [Field K] {A A₀ z x y : K}
    (hz : z ≠ 0) (hx : x^2=z*A) (hy : y^2=z*A₀) :
    (x/y)^2 = A/A₀ := by
  rw [div_pow,hx,hy,mul_div_mul_left _ _ hz]

/-- X = log M, c = log C, e = log E. Bounds on both local branch
masses imply the small-bias hypothesis for a single nontrivial row. -/
theorem row {p q u X c e : ℝ}
    (hu : 2 ≤ u) (hc : 0 ≤ c) (he : 0 ≤ e)
    (big : 12*u*(c+e) ≤ X) (total : X-e ≤ p+q)
    (pos : p ≤ u/(2*u-1)*X + c) (neg : q ≤ u/(2*u-1)*X + c) :
    |p-q| ≤ (p+q)/u := by
  have h : 0 < u := by linarith
  have hX : 0 ≤ X := le_trans (by positivity) big
  have h' : 0 < 2*u-1 := by linarith
  have b : u/(2*u-1)*X * (2*u) ≤ u*X+2*X/3 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ h']
    nlinarith [mul_le_mul_of_nonneg_right hu hX]
  apply (le_div_iff₀ h).mpr
  have t := mul_le_mul_of_nonneg_right (twoCaps rfl pos neg) h.le
  nlinarith [mul_le_mul_of_nonneg_left total h.le,
    mul_le_mul_of_nonneg_left (show 1 ≤ u by linarith) he,
    mul_nonneg h.le he, mul_nonneg h.le hc]

/-- At most N rational places carrying at most d patterns each.
For bias at most 1/(16d), the free mass and second moment estimates
in the audit give these two numerical hypotheses. -/
theorem count {N d W B : ℝ} (hd : 0 < d) (hn : 0 ≤ N)
    (mass : 7/8 ≤ W) (moment : B ≤ 1/(128*d^2))
    (cover : W^2 ≤ N*d*B) : 98*d ≤ N := by
  have h := cover.trans (mul_le_mul_of_nonneg_left moment (by positivity))
  have h' : (7/8:ℝ)^2 ≤ N*d*(1/(128*d^2)) :=
    (pow_le_pow_left₀ (by norm_num) mass 2).trans h
  field_simp at h'
  linarith

#print axioms cross
#print axioms compare
#print axioms probe
#print axioms quotient
#print axioms row
#print axioms count
end Granville.Budget33
