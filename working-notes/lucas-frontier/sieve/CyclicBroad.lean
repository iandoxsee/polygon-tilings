import CyclicExtraction

/-! Uniform exclusion of the common-sum test for arbitrary odd squarefree
coefficient support. The odd and two-adic tests use the same data.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.CyclicBroad
open Finset CyclicExtraction SplitFamilies LiftRows SplitLucas SplitCutoff FiniteTwo

variable {K : Type*} [Field K] [CharP K 2]
    {N M a D D₀ : ℕ} {double delta : Bool} [NeZero N]

/-- Retain the original rows for the two-adic bound. In the ordinary
case j=1 is enough. For N=1 the cubic binomial is needed. -/
theorem two (om : Odd M) (hm : 1 < M)
    (h : Data K M N a double delta) (ha : 3 ≤ a) :
    TwoTest K N M (2^(reduced a double)) := by
  have big : 2 ≤ reduced a double := by unfold reduced; split <;> omega
  have rel : a = if double then reduced a double + 1 else reduced a double := by
    unfold reduced; cases double <;> simp; omega
  by_cases hn : N = 1
  · subst N
    have ea : 2^a = if double then 2*2^(reduced a double) else 2^(reduced a double) := by
      split at rel
      · rename_i pos
        rw [if_pos pos]
        exact (congrArg (2^· : ℕ → ℕ) rel).trans (pow_succ' _ _)
      · rename_i neg
        rw [if_neg neg]
        exact congrArg (2^· : ℕ → ℕ) rel
    have t := to_required (E:=2^(reduced a double)) (pow_dvd_pow 2 big) ea
      (Nat.pow_le_pow_right (by decide : 0 < 2) ha) om hm h
    simpa only [Required,TwoTest,if_true] using t
  rw [TwoTest,if_neg hn]
  obtain ⟨c,all⟩ := to_uniform om hm (to_common om hm hn h) rfl big rel
  refine ⟨c,?_⟩
  intro k ok lk
  have hN : 1 < N := by have := NeZero.ne N; omega
  have eq := all k ok lk 1 (by decide) hN (by simp)
  rw [← atom_bit K om] at eq
  simpa only [test,mul_one,atom] using eq

theorem tests (on : Odd N) (d : D ∣ D₀) (cp : N.Coprime D)
    (od : Odd D) (sf : Squarefree D) (om : Odd M) (hm : 1 < M)
    (ml : 1 < N → M = N*D) (ms : N = 1 → 3 ∣ M ∧ M ≤ 3*D₀)
    (root : ∃ t : K, IsPrimitiveRoot t M) (h : Data K M N a double delta) :
    Tests K a N D₀ := by
  obtain ⟨z,hz⟩ := root
  refine ⟨D,M,reduced a double,z,d,cp,hz,om,ml,ms,?_,od,sf,?_,two om hm h⟩
  · intro ha
    rw [← pow_succ']
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    unfold reduced; split <;> omega
  · intro hn
    have r := LiftRows.raw om hm (rows (to_common om hm hn.ne' h))
    have div : M/N = D := by rw [ml hn,Nat.mul_div_cancel_left _ on.pos]
    rwa [div] at r

theorem impossible (on : Odd N) (pos : 0 < D₀) (d : D ∣ D₀) (cp : N.Coprime D)
    (od : Odd D) (sf : Squarefree D) (om : Odd M) (hm : 1 < M)
    (ml : 1 < N → M = N*D) (ms : N = 1 → 3 ∣ M ∧ M ≤ 3*D₀)
    (large : 4*D₀*(8*∑ d ∈ D₀.divisors, d)^4 ≤ 2^a*N)
    (root : ∃ t : K, IsPrimitiveRoot t M) : ¬Data K M N a double delta :=
  fun h => excludes on pos large (tests on d cp od sf om hm ml ms root h)

#print axioms two
#print axioms tests
#print axioms impossible
end FirstPrimes.CyclicBroad
