import OrbitSeven
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.IntervalCases

/-!
# Four explicit seventh-term rows, for one entire congruence family

The calculations use Lean's kernel and norm_num. The 97 and 281 rows
have the same rotation. All tested primes are 1 modulo 8.
-/

namespace FirstPrimes.OddOrbit.Seven
open FirstPrimes.Lucas

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private theorem base_row (i : Fin 4) :
    ∃ c b, ∀ j : ℕ, (j : ZMod 7) ≠ 0 → legendreSym (test i) (U 1 (-54990) j) =
      sign (word (rotate i (tag j))) * sign c * sign b ^ j := by
  rcases (show ∀ k : Fin 4, k=0 ∨ k=1 ∨ k=2 ∨ k=3 by decide) i with rfl|rfl|rfl|rfl
  · refine ⟨false,false,extend_row 0 false false (by decide) ?_ ?_⟩
    · norm_num [test,U,sign]
    · intro j hj hk
      interval_cases j <;> norm_num [test,U] <;> decide
  · refine ⟨false,false,extend_row 1 false false (by decide) ?_ ?_⟩
    · norm_num [test,U,sign]
    · intro j hj hk
      interval_cases j <;> norm_num [test,U] <;> decide
  · refine ⟨true,true,extend_row 2 true true (by decide) ?_ ?_⟩
    · letI : Fact (Nat.Prime 41) := ⟨by decide⟩
      change legendreSym 41 (U 1 (-54990) 8) = -1
      norm_num [U]
    · intro j hj hk
      interval_cases j <;> norm_num [test,U] <;> decide
  · refine ⟨false,true,extend_row 3 true false (by decide) ?_ ?_⟩
    · letI : Fact (Nat.Prime 113) := ⟨by decide⟩
      change legendreSym 113 (U 1 (-54990) 8) = -1
      norm_num [U]
    · intro j hj hk
      interval_cases j <;> norm_num [test,U] <;> decide

private theorem scaled {P Q : ℤ} {l : ℕ} (he : Q ≡ 54990 * P^2 [ZMOD (l:ℤ)]) (j : ℕ) :
    U P (-Q) (j+1) ≡ P^j * U 1 (-54990) (j+1) [ZMOD (l:ℤ)] := by
  induction j using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more j ih jh =>
    rw [U.eq_3 P (-Q) (j+1), U.eq_3 (1:ℤ) (-54990) (j+1)]
    apply Int.ModEq.trans (((Int.ModEq.refl P).mul jh).add (he.neg.mul ih))
    unfold Int.ModEq
    congr 1
    ring

private theorem sign_mul (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> decide

private theorem power {l : ℕ} [Fact l.Prime] (x : ℤ) (j : ℕ) :
    legendreSym l (x^j) = legendreSym l x ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,pow_succ,legendreSym.mul,ih]

private theorem translated_row {P Q : ℤ} (hc : IsCoprime P Q)
    (hQ : Q ≡ 54990 * P^2 [ZMOD 126281681]) (i : Fin 4) :
    ∃ c b, ∀ j : ℕ, (j : ZMod 7) ≠ 0 → legendreSym (test i) (U P (-Q) j) =
      sign (word (rotate i (tag j))) * sign c * sign b ^ j := by
  have hd : (test i : ℤ) ∣ 126281681 :=
    (show ∀ k, (test k : ℤ) ∣ 126281681 by decide) i
  have he := hQ.of_dvd hd
  have hu : (P : ZMod (test i)) ≠ 0 := by
    intro hz
    have hq := (ZMod.intCast_eq_intCast_iff _ _ _).mpr he
    rw [Int.cast_mul,Int.cast_pow,hz,sq,zero_mul,mul_zero] at hq
    exact (Nat.prime_iff_prime_int.mp (testPrime i).out).not_unit
      (hc.isUnit_of_dvd' ((CharP.intCast_eq_zero_iff _ _ _).mp hz)
        ((CharP.intCast_eq_zero_iff _ _ _).mp hq))
  obtain ⟨c,b,hrow⟩ := base_row i
  have existsBit : ∃ a, legendreSym (test i) P = sign a := by
    rcases legendreSym.eq_one_or_neg_one _ hu with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨a,ha⟩ := existsBit
  refine ⟨c ^^ a,b ^^ a,?_⟩
  rintro (_|j) hj
  · exact False.elim (hj rfl)
  have hs : legendreSym (test i) (U P (-Q) (j+1)) =
      legendreSym (test i) (P^j * U 1 (-54990) (j+1)) := by
    unfold legendreSym
    rw [(ZMod.intCast_eq_intCast_iff _ _ _).mpr (scaled he j)]
  rw [hs,legendreSym.mul,power,ha,hrow (j+1) hj,sign_mul,sign_mul,mul_pow,
    pow_succ (sign a) j]
  cases a <;> simp only [sign, Bool.false_eq_true, if_false, if_true] <;> ring

/-- For every index above two with the indicated prime support, and
every coprime coefficient pair satisfying one congruence, there is a
first prime divisor of odd valuation away from the discriminant. -/
theorem family {P Q : ℤ} {n : ℕ} (hc : IsCoprime P Q)
    (hQ : Q ≡ 54990 * P^2 [ZMOD 126281681])
    (hn : 2<n) (hs : ∀ p : ℕ, p.Prime → p ∣ n → allowed p) :
    ∃ p, OddAt P (-Q) p n :=
  seven_from_rows hn hc.neg_right hs (translated_row hc hQ)

end FirstPrimes.OddOrbit.Seven
