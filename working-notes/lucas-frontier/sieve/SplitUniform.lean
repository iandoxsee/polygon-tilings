import SplitLucas
import OddPowerSum
import OddRaw
import FiniteTwo

/-! All remaining odd and dyadic indices. The arithmetic transfer
is still a hypothesis. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SplitUniform
open Finset LargeTwo SplitCutoff SplitLucas OddRaw
variable {K : Type*} [Field K] [CharP K 2]
variable {M N D₀ D a : ℕ} {z : K}

theorem edge (hm : 1 < M) (i : ℕ) :
    T K M i + T K M (i+1) = ∑ t ∈ primitiveRoots M K, t^(i+1) := by
  unfold T g
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  have den := denom_ne (isPrimitiveRoot_of_mem_primitiveRoots ht) hm (Nat.coprime_one_right M)
  rw [← add_div, div_eq_iff den, pow_succ t (i+1), mul_add, mul_one, pow_one]

theorem telescope (hm : 1 < M) (i j : ℕ) (le : i ≤ j) :
    T K M i + T K M j = ∑ k ∈ Ioc i j, ∑ t ∈ primitiveRoots M K, t^k := by
  induction j, le using Nat.le_induction with
  | base => simp [CharTwo.add_self_eq_zero]
  | succ j h ih =>
    rw [sum_Ioc_succ_top h, ← ih, ← edge hm, add_assoc, ← add_assoc (T K M j),
      CharTwo.add_self_eq_zero, zero_add]

theorem trace_bit (odd : Odd M) (hz : IsPrimitiveRoot z M) (hm : 1 < M) (i : ℕ) :
    T K M i + T K M (4*i) = (FiniteOdd.bit M i : K) := by
  rw [telescope hm _ _ (by omega)]
  simp_rw [OddPowerSum.power_sum odd hz]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, FiniteOdd.bit,
    ← CharP.natCast_eq_natCast_mod K 2]

theorem not_raw (on : Odd N) (lo : 7 ≤ N)
    (bound : (D₀ = 1 ∧ N ≤ 64) ∨ (D₀ = 3 ∧ N ≤ 1024))
    (om : Odd M) (hz : IsPrimitiveRoot z M) (hm : M = Nat.lcm D₀ N) :
    ¬Raw K M (M/N) N := by
  intro raw
  have lt : 1 < M := by
    rw [hm]
    have h := Nat.lcm_pos (show 0 < D₀ by omega) on.pos
    exact lt_of_lt_of_le (by omega : 1 < N) (Nat.le_of_dvd h (Nat.dvd_lcm_right _ _))
  obtain ⟨j,_,_,hj,diff⟩ := FiniteOdd.finite_odd on lo bound
  have eq := OddRaw.four om on lt raw hj
  rw [trace_bit om hz lt,trace_bit om hz lt, CharP.natCast_eq_natCast K 2] at eq
  apply diff
  rw [← hm]
  unfold Nat.ModEq at eq
  simpa only [FiniteOdd.bit, Nat.mod_mod] using eq

/-- The tests arise from the sum over lifts at M and the unsummed tests for the smallest odd parts. -/
def DataAt (K : Type*) [Field K] (D₀ N E : ℕ) [NeZero N] : Prop :=
  let L := FiniteTwo.conductor N D₀
  (∃ z : K, IsPrimitiveRoot z L) ∧
  (7 ≤ N → Raw K L (L/N) N) ∧
  (N ≤ 5 → FiniteTwo.Required K L N E)

variable [NeZero N]

theorem impossible {E b : ℕ} (on : Odd N) (hd : D₀=1 ∨ D₀=3)
    (ep : E = 2^b) (lo : 12 < E*N) : ¬DataAt K D₀ N E := by
  rintro ⟨⟨z,hz⟩,main,tiny⟩
  by_cases big : 7 ≤ N
  · have raw := main big
    obtain ⟨d,dvd,cp,od,sf,eq⟩ :
        ∃ d, d ∣ D₀ ∧ N.Coprime d ∧ Odd d ∧ Squarefree d ∧
           FiniteTwo.conductor N D₀ = N*d := by
      rw [FiniteTwo.conductor, if_neg (by omega)]
      by_cases dv : D₀ ∣ N
      · exact ⟨1, one_dvd _, Nat.coprime_one_right _, by decide, squarefree_one,
          by rw [Nat.lcm_eq_left dv,mul_one]⟩
      have h3 : D₀ = 3 := hd.resolve_left (fun e => dv (by rw [e]; simp))
      subst D₀
      have c := (Nat.prime_three.coprime_iff_not_dvd.mpr dv).symm
      exact ⟨3,dvd_refl _,c,by decide, (Nat.prime_iff.mp Nat.prime_three).squarefree,
        c.lcm_eq_mul⟩
    have test : OddTest K N d := by
      have rr := raw
      have zz := hz
      rw [eq, Nat.mul_div_cancel_left _ on.pos] at rr
      rw [eq] at zz
      exact RawDescent.to_test zz (by omega) on od sf cp rr
    have pos : 0 < D₀ := by rcases hd with rfl|rfl <;> decide
    have h := first_bound on (by omega) (Nat.pos_of_dvd_of_pos dvd pos) cp test
    have ub := OddSize.fixed_size on pos dvd h
    have bounds : (D₀=1 ∧ N ≤ 64) ∨ (D₀=3 ∧ N ≤ 1024) := by
      rcases hd with rfl|rfl
      · exact Or.inl ⟨rfl, ub.trans (by decide)⟩
      · exact Or.inr ⟨rfl, ub.trans (by decide)⟩
    have hm : FiniteTwo.conductor N D₀ = Nat.lcm D₀ N := by
      rw [FiniteTwo.conductor, if_neg (by omega),Nat.lcm_comm]
    have om : Odd (FiniteTwo.conductor N D₀) := by
      rw [hm]
      have od : Odd D₀ := by rcases hd with rfl|rfl <;> decide
      exact Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr
        (od.mul on)).of_dvd_left (Nat.lcm_dvd_mul _ _))
    exact not_raw on big bounds om hz hm raw
  · have small : N=1 ∨ N=3 ∨ N=5 := by rw [Nat.odd_iff] at on; omega
    exact FiniteTwo.tiny small hd hz ep lo (tiny (by omega))

/-- Conditional assembly. For 4 exactly dividing Q take b=a.
For 8 exactly dividing Q take b=a-1 (truncated at zero). -/
theorem witness {P Q : ℤ} {b : ℕ} (co : P.gcd Q = 1) (hp : P ≠ 0)
    (disc : 4*Q < P^2) (hq : 4 ∣ Q) (on : Odd N) (hd : D₀=1 ∨ D₀=3)
    (ba : b ≤ a) (lo : 12 < 2^b*N)
    (transfer : EvenOutside (CyclotomicValuation.signedPart P (-Q) (2^a*N)) (2^a*N) →
      DataAt K D₀ N (2^b)) :
    Witness P Q (2^a*N) := by
  have lt : 1 < 2^a*N := lt_of_lt_of_le (by omega : 1 < 2^b*N)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ba))
  by_contra fail
  exact impossible on hd rfl lo (transfer (outside co hp disc (dvd_trans (by decide) hq) lt fail))

#print axioms trace_bit
#print axioms not_raw
#print axioms impossible
#print axioms witness
end FirstPrimes.SplitUniform
