import LucasArch27

namespace Granville.RationalTriple
open LayerPrimitive LucasContact

variable {P Q : ℤ}

private lemma trace_formula {F : Type} [Field F] (a b : F)
    (s : (P:F) = a+b) (p : (Q:F) = a*b) (t : ℕ) :
    (V P Q t:F) = a^t + b^t := by
  match t with
  | 0 => norm_num [V]
  | 1 => simpa [V] using s
  | j+2 =>
    rw [V, Int.cast_sub, Int.cast_mul, Int.cast_mul,
      trace_formula a b s p (j+1), trace_formula a b s p j, s, p]
    simp only [pow_succ]
    ring

private lemma normI (x : ℤ) : ‖(x:ℂ)‖ = (x.natAbs:ℝ) := by
  rw [Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]

/-- Uniform absolute floor on the house of the two Lucas roots. -/
theorem heightFloor {P Q : ℤ} {a b : ℂ} {H : ℝ} (hp : Admissible P Q)
    (s : (P:ℂ)=a+b) (p : (Q:ℂ)=a*b) (ha : ‖a‖ ≤ H) (hb : ‖b‖ ≤ H) :
    2 ≤ H^2 := by
  by_contra! h
  have h0 : 0 ≤ H := (norm_nonneg a).trans ha
  have h1 : H < 3/2 := by nlinarith
  have bp : (P.natAbs:ℝ) < 3 := by
    rw [← normI,s]
    linarith only [norm_add_le a b,ha,hb,h1]
  have bq : (Q.natAbs:ℝ) < 2 := by
    rw [← normI,p,norm_mul]
    rw [sq] at h
    exact (mul_le_mul ha hb (norm_nonneg _) h0).trans_lt h
  have vp : ((V P Q 6).natAbs:ℝ) < 16 := by
    rw [← normI,trace_formula a b s p 6]
    have ht : H^6 < 8 := by
      rw [show H^6 = (H^2)^3 by ring]
      exact (pow_lt_pow_left₀ h (sq_nonneg _) (by decide : 3 ≠ 0)).trans_le (by norm_num)
    apply (norm_add_le _ _).trans_lt
    rw [norm_pow,norm_pow]
    linarith only [ht,pow_le_pow_left₀ (norm_nonneg _) ha 6,pow_le_pow_left₀ (norm_nonneg _) hb 6]
  have bp' : P.natAbs < 3 := by exact_mod_cast bp
  have bq' : Q.natAbs < 2 := by exact_mod_cast bq
  have vp' : (V P Q 6).natAbs < 16 := by exact_mod_cast vp
  have pp := hp.1
  have qq := hp.2.1
  have dd := hp.2.2.2.1
  have u3 := hp.2.2.2.2 3 (by decide)
  have p' : P = -2 ∨ P = -1 ∨ P = 1 ∨ P = 2 := by omega
  have q' : Q = -1 ∨ Q = 1 := by omega
  rcases p' with rfl|rfl|rfl|rfl <;> rcases q' with rfl|rfl <;>
    first | exact vp'.not_ge (by decide) | exact dd (by decide) | exact u3 (by decide)
#print axioms heightFloor
end Granville.RationalTriple
