import SplitReturn

/-! Reciprocity for the sampled sequences in §1 of split-four.md.
The remaining arithmetic input is the Jacobi symbol of the signed
coefficient. We use the additive convention C = -Q throughout.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SplitReturn
open FirstPrimes.Lucas FirstPrimes.CycloOrder NumberTheorySymbols

def CoefficientLaw : Prop :=
  ∀ B D : ℤ, 0 < B → IsCoprime B D → 4 ∣ D → 0 < B^2+4*D →
    ∃ χ : ℤ, χ^2 = 1 ∧ ∀ j : ℕ, 0 < j → J(D | (U B D (j+1)).natAbs) = χ^j

theorem U_power (P C : ℤ) (j : ℕ) : U P C (j+1) ≡ P^j [ZMOD C] := by
  induction j with
  | zero => simp [U]
  | succ j ih =>
    rw [U.eq_3,pow_succ']
    have z : C * U P C j ≡ 0 [ZMOD C] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simpa only [add_zero] using (ih.mul_left P).add z

variable {P C : ℤ}

theorem odd_base (cop : IsCoprime P C) (four : 4 ∣ C) : P%2 = 1 := by
  have ne : ¬(2:ℤ) ∣ P := fun h =>
    (by decide : ¬ IsUnit (2:ℤ)) (cop.isUnit_of_dvd' h (dvd_trans (by decide) four))
  omega

/-- At odd indices the term is 1 modulo four. At even indices it is
the first coefficient modulo four. -/
theorem residues (cop : IsCoprime P C) (four : 4 ∣ C) (k : ℕ) :
    U P C (2*k+1) % 4 = 1 ∧ U P C (2*k+2) % 4 = P%4 := by
  have odd := odd_base cop four
  have sq : P^2 ≡ 1 [ZMOD 4] := by
    show P^2 % 4 = 1 % 4
    rw [pow_two,Int.mul_emod]
    rcases (show P%4 = 1 ∨ P%4 = 3 by omega) with e|e <;> rw [e] <;> decide
  have first := (U_power P C (2*k)).of_dvd four
  rw [pow_mul] at first
  have h : U P C (2*k+1) ≡ 1 [ZMOD 4] := by
    simpa only [one_pow] using first.trans (sq.pow k)
  have second := (U_power P C (2*k+1)).of_dvd four
  rw [pow_succ,pow_mul] at second
  have g : U P C (2*k+2) ≡ P [ZMOD 4] := by
    simpa only [one_pow,one_mul] using second.trans ((sq.pow k).mul_right P)
  exact ⟨h,g⟩

theorem odd_term (cop : IsCoprime P C) (four : 4 ∣ C) {i : ℕ} (hi : 0 < i) :
    Odd (U P C i).natAbs := by
  have odd := odd_base cop four
  rw [Nat.odd_iff]
  rcases Nat.even_or_odd i with e|⟨k,rfl⟩
  · obtain ⟨k,eq⟩ := e
    have := (residues cop four (k-1)).2
    rw [show 2*(k-1)+2 = i by omega] at this
    omega
  · have := (residues cop four k).1
    omega

theorem reciprocity (hp : 0 < P) (cop : IsCoprime P C) (four : 4 ∣ C) (disc : 0 < P^2+4*C)
    (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (co : i.Coprime j) :
    J(U P C i | (U P C j).natAbs) = J(U P C j | (U P C i).natAbs) := by
  have oddIndex {k : ℕ} (ok : Odd k) : (U P C k).natAbs%4 = 1 := by
    obtain ⟨l,rfl⟩ := ok
    have := (residues cop four l).1
    have pos := positive hp disc (by omega : 0 < 2*l+1)
    omega
  have hi' := Int.natAbs_of_nonneg (positive hp disc hi).le
  have hj' := Int.natAbs_of_nonneg (positive hp disc hj).le
  have h : J((U P C i).natAbs | (U P C j).natAbs) =
      J((U P C j).natAbs | (U P C i).natAbs) := by
    rcases Nat.even_or_odd i with e|o
    · have oj : Odd j := by
        apply Nat.not_even_iff_odd.mp
        intro ej
        have d := Nat.dvd_gcd (even_iff_two_dvd.mp e) (even_iff_two_dvd.mp ej)
        rw [co.gcd_eq_one] at d
        contradiction
      exact jacobiSym.quadratic_reciprocity_one_mod_four' (odd_term cop four hi) (oddIndex oj)
    · exact jacobiSym.quadratic_reciprocity_one_mod_four (oddIndex o) (odd_term cop four hj)
  rw [hi',hj'] at h
  exact h

theorem trace_positive (hp : 0 < P) (disc : 0 < P^2+4*C) (d : ℕ) :
    0 < V P C d := by
  induction d with
  | zero => simp [V]
  | succ d ih =>
    have u : 0 ≤ U P C d := by
      by_cases z : d = 0
      · simp [z,U]
      · exact (positive hp disc (by omega)).le
    have h := add_pos_of_pos_of_nonneg (mul_pos hp ih) (mul_nonneg disc.le u)
    rw [← companion_step] at h
    omega

theorem sampleLaw (coef : CoefficientLaw) (hp : 0 < P) (cop : IsCoprime P C)
    (four : 4 ∣ C) (disc : 0 < P^2+4*C) : SampleLaw P C := by
  apply sampled_of_euclidean
  intro d hd
  have vp := trace_positive hp disc d
  have vc := sampled_coprime cop hd
  have vf : (4:ℤ) ∣ -(-C)^d := Int.dvd_neg.mpr (dvd_pow (Int.dvd_neg.mpr four) hd.ne')
  have vd : 0 < (V P C d)^2+4*(-(-C)^d) := by
    rw [sampled_discriminant]
    exact mul_pos disc (pow_pos (positive hp disc hd) _)
  obtain ⟨χ,hχ,form⟩ := coef _ _ vp vc vf vd
  exact ⟨χ,euclidean_of_symbols hχ (reciprocity vp vc vf vd) form⟩

#print axioms U_power
#print axioms reciprocity
#print axioms sampleLaw
end FirstPrimes.SplitReturn
