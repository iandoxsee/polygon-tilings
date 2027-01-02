import Rigidity29

noncomputable section
namespace Granville.Rigidity29
open Audit28
variable {P Q R S : ℤ} {n : ℕ} {ζ : ℂ}

def UniqueRatio (P Q : ℤ) (n : ℕ) :=
  ∀ R S : ℤ, B R S ≤ B P Q → payload P Q n ∣ (S*P^2-Q*R^2).natAbs → S*P^2=Q*R^2

lemma recover {m : ℕ} (hp : Admissible P Q)
    (big : 8 * B P Q^2 < (m:ℝ)) :
    ∀ R S : ℤ, B R S ≤ B P Q → m ∣ (S*P^2-Q*R^2).natAbs → S*P^2=Q*R^2 := by
  intro R S bd dv
  by_contra ne
  have low := lower_det ne dv
  have a : |(Q:ℝ)| ≤ B P Q := le_max_right _ _
  have b : |(S:ℝ)| ≤ B P Q := (le_max_right _ _).trans bd
  have h : (0:ℝ) ≤ B P Q := zero_le_one.trans (B_ge hp)
  have c : |(P:ℝ)^2| ≤ 4*B P Q := by
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith only [show (P:ℝ)^2/4 ≤ B P Q from le_max_left _ _]
  have d : |(R:ℝ)^2| ≤ 4*B P Q := by
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith only [show (R:ℝ)^2/4 ≤ B P Q from (le_max_left _ _).trans bd]
  have g := low.trans (abs_sub _ _)
  rw [abs_mul,abs_mul] at g
  nlinarith only [big,g,mul_le_mul b c (abs_nonneg _) h,mul_le_mul a d (abs_nonneg _) h]

lemma unique_ratio (hp : Admissible P Q)
    (big : 8 * B P Q^2 < (payload P Q n:ℝ)) : UniqueRatio P Q n := recover hp big

lemma unshifted (hp : Admissible P Q) (hn : 30<n)
    (close : Close P Q n ζ)
    (small : (payload P Q n:ℝ) ≤ 8 * B P Q^2)
    (high : 2^(n+4) < B P Q^(depth n-3)) :
    |traceRoot ζ - (P:ℝ)^2/Q| < 1/(2*|(Q:ℝ)|^2) := by
  have hh : 0<B P Q := lt_of_lt_of_le zero_lt_one (B_ge hp)
  have nq : (Q:ℝ) ≠ 0 := by exact_mod_cast hp.2.1
  have pq := abs_pos.mpr nq
  have bd := close.2.trans (mul_le_mul_of_nonneg_left small (by positivity))
  have x := depth_ge hn
  have tight : |(P:ℝ)^2-traceRoot ζ*Q| * B P Q < 1 / 2 := by
    apply (mul_lt_mul_iff_left₀ (pow_pos hh (depth n-1))).mp
    rw [mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
    apply bd.trans_lt
    rw [show depth n-1 = (depth n-3)+2 by omega,pow_add]
    rw [pow_add] at high
    nlinarith only [mul_lt_mul_of_pos_right high (pow_pos hh 2)]
  have q := (mul_le_mul_of_nonneg_left
    (show |(Q:ℝ)| ≤ B P Q from le_max_right _ _) (abs_nonneg _)).trans_lt tight
  rw [← mul_div_cancel_right₀ (traceRoot ζ) nq,← sub_div,abs_div,abs_sub_comm]
  apply (div_lt_div_iff₀ pq (by positivity)).mpr
  nlinarith only [mul_lt_mul_of_pos_right q pq]

/-- Large primitive modulus gives rational reconstruction. A smaller one
    forces an ordinary approximation to a trace independent of the modulus. -/
theorem fork (hp : Admissible P Q) (hn : 30<n)
    (high : 2^(n+4) < B P Q^(depth n-3)) :
    UniqueRatio P Q n ∨ ∃ ζ ∈ primitiveRoots n ℂ,
      |traceRoot ζ - (P:ℝ)^2/Q| < 1/(2*|(Q:ℝ)|^2) := by
  rcases lt_or_ge (8 * B P Q^2) (payload P Q n:ℝ) with big|small
  · exact Or.inl (unique_ratio hp big)
  obtain ⟨ζ,h⟩ := close_exists hp hn
  exact Or.inr ⟨ζ,h.1,unshifted hp hn h small high⟩

#print axioms fork
end Granville.Rigidity29

