import FirstPrimes.TargetEquivalence

/-! The residue tests on the explicit expressions in §§2–3. These lemmas
do not assume that the expressions are the relevant cyclotomic factors. -/
namespace FirstPrimes.EarlyResidue
open FirstPrimes.Lucas FirstPrimes.LucasTarget

variable {P C : ℤ}

theorem odd_trace (a : Admissible P C) (j : ℕ) : Odd (V P C (2^j)) := by
  induction j with
  | zero => simpa [V] using a.oddP
  | succ j ih =>
    rw [pow_succ,V_mul,V.eq_3,V.eq_2,V.eq_1]
    obtain ⟨b,hb⟩ := ih
    exact ⟨2*b*b+2*b-(-C)^(2^j),by rw [hb];ring⟩

theorem mod_square {x : ℤ} (o : Odd x) : (x:ZMod 8)^2=1 := by
  obtain ⟨b,rfl⟩ := o
  push_cast
  exact (by decide +kernel : ∀ z : ZMod 8, (2*z+1)^2=1) b

theorem mod_power {x : ℤ} (o : Odd x) (j : ℕ) : (x:ZMod 8)^(2^(j+1))=1 := by
  rw [pow_succ',pow_mul,mod_square o,one_pow]

theorem trace_residue (a : Admissible P C) (j : ℕ) :
    (↑(V P C (2^(j+2))):ZMod 8) = 7 := by
  rw [pow_succ _ (j+1),V_mul,V.eq_3,V.eq_2,V.eq_1]
  push_cast
  rw [← sq,mod_square (odd_trace a _)]
  have r := mod_power a.oddC.neg j
  rw [Int.cast_neg] at r
  rw [r]
  decide

theorem three_residue (a : Admissible P C) (j : ℕ) :
    (↑(V P C (2^(j+1))^2 - 3*C^(2^(j+1)):ℤ):ZMod 8) = 6 := by
  push_cast
  rw [mod_square (odd_trace a _),mod_power a.oddC]
  decide

theorem five_residue (a : Admissible P C) (j : ℕ) :
    (↑(V P C (2^(j+1))^4 - 5*C^(2^(j+1))*V P C (2^(j+1))^2 +
        5*(C^(2^(j+1)))^2:ℤ):ZMod 8) = 1 := by
  push_cast
  have r (x : ZMod 8) : x^4=(x^2)^2 := by ring
  rw [r,mod_square (odd_trace a _),mod_power a.oddC]
  decide

theorem five_exclusion (a : Admissible P C) (j : ℕ) (y : ℤ) :
    V P C (2^(j+1))^4 - 5*C^(2^(j+1))*V P C (2^(j+1))^2 +
        5*(C^(2^(j+1)))^2 ≠ 5*y^2 := by
  intro eq
  have r := five_residue a j
  rw [eq,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at r
  exact (by decide +kernel : ∀ z : ZMod 8, 5*z^2 ≠ 1) y r

end FirstPrimes.EarlyResidue
