import Ramanujan
import LargeTwo

/-! Small odd parts in the split-factor test for D₀ = 1 or 3.

The calculation is in an arbitrary characteristic-two field containing
a primitive root of the required order. Only differences of the sums G
are needed. The Ramanujan identity computes each edge of a short path,
without specifying individual roots or their coordinates.

Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.FiniteTwo
open Finset ArithmeticFunction LargeTwo
variable {K : Type*} [Field K] [CharP K 2] {M N E : ℕ} {z : K}

/-- Characteristic-two Ramanujan sum at squarefree odd conductor. -/
theorem powers (hz : IsPrimitiveRoot z M) (odd : Odd M) (sf : Squarefree M) (i : ℕ) :
    (∑ t ∈ primitiveRoots M K, t^i) = if M.Coprime i then 1 else 0 := by
  have pos := odd.pos
  letI : NeZero M := ⟨pos.ne'⟩
  have perm : (∑ t ∈ primitiveRoots M K, t^i) =
      ∑ j ∈ range M with M.Coprime j, z^(j*i) := by
    symm
    refine sum_bij (fun j _ => z^j) ?_ ?_ ?_ ?_
    · intro j hj
      exact (mem_primitiveRoots pos).mpr (hz.pow_of_coprime _ (mem_filter.mp hj).2.symm)
    · intro j hj k hk
      exact hz.pow_inj (mem_range.mp (mem_filter.mp hj).1) (mem_range.mp (mem_filter.mp hk).1)
    · intro t ht
      rw [mem_primitiveRoots pos,hz.isPrimitiveRoot_iff] at ht
      obtain ⟨j,lt,cop,eq⟩ := ht
      exact ⟨j,mem_filter.mpr ⟨mem_range.mpr lt,cop.symm⟩,eq⟩
    · intro j _
      exact pow_mul z j i
  rw [perm,Spacing.ramanujan pos hz,← Spacing.sieve K pos]
  apply sum_congr rfl
  intro h hh
  have d := (Nat.mem_divisors.mp hh).1
  have s1 := sf.squarefree_of_dvd d
  have s2 := sf.squarefree_of_dvd (Nat.div_dvd_of_dvd d)
  have one : (h : K) = 1 := by
    obtain ⟨k,rfl⟩ := Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr odd).of_dvd_left d)
    simp [two_mul,CharTwo.add_self_eq_zero]
  simp [one,moebius_apply_of_squarefree s1,moebius_apply_of_squarefree s2,
    CharTwo.neg_eq, mul_ite]

omit [CharP K 2] in
theorem period (K : Type*) [Field K] (M E i : ℕ) : g M E K (i%M) = g M E K i := by
  apply sum_congr rfl
  intro t ht
  have hp := isPrimitiveRoot_of_mem_primitiveRoots ht
  simpa only [← hp.eq_orderOf] using
    congrArg (fun x : K => x/(1+t^E)) (pow_mod_orderOf t i)

/-- One step of length E in the cyclic group. -/
theorem edge (hz : IsPrimitiveRoot z M) (odd : Odd M) (sf : Squarefree M)
    (hM : 1 < M) (cop : M.Coprime E) (i : ℕ) :
    g M E K i + g M E K ((i+E)%M) = if M.Coprime i then 1 else 0 := by
  rw [period,← powers hz odd sf i]
  unfold g
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  have den := denom_ne (isPrimitiveRoot_of_mem_primitiveRoots ht) hM cop
  rw [← add_div,pow_add,div_eq_iff den,mul_add,mul_one]

/-- The test before fixing j = 1 in (8), with reduced G-arguments. -/
noncomputable def bit (K : Type*) [Field K] (M N E k j : ℕ) : K :=
  g M E K ((k + j*(M/N))%M) + g M E K ((k + j*(M/N)*((M+1)/2))%M)

theorem bit_eq (K : Type*) [Field K] (M N E k j : ℕ) :
    bit K M N E k j = ∑ t ∈ primitiveRoots M K,
      ((t^(j*(M/N)) + t^(j*(M/N)*((M+1)/2))) / (1+t^E)) * t^k := by
  rw [bit,period,period]
  unfold g
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [← add_div,pow_add,pow_add,← mul_add,div_mul_eq_mul_div,mul_comm (t^k)]

def Uniform (K : Type*) [Field K] (M N E : ℕ) : Prop :=
  ∃ C : K, ∀ k, Odd k → k < E → ∀ j, 0 < j → j < N →
    N.Coprime j → bit K M N E k j = C

theorem clash (hz : IsPrimitiveRoot z M) (odd : Odd M) (sf : Squarefree M)
    (hM : 1 < M) (cop : M.Coprime E) (i : ℕ) (hi : M.Coprime i) :
    g M E K i ≠ g M E K ((i+E)%M) := by
  intro eq
  have a := edge hz odd sf hM cop i
  rw [eq,CharTwo.add_self_eq_zero,if_pos hi] at a
  exact zero_ne_one a

theorem same (hz : IsPrimitiveRoot z M) (odd : Odd M) (sf : Squarefree M)
    (hM : 1 < M) (cop : M.Coprime E) (i : ℕ) (hi : ¬M.Coprime i) :
    g M E K i = g M E K ((i+E)%M) := by
  rw [← CharTwo.add_eq_zero,edge hz odd sf hM cop i,if_neg hi]

theorem five (hz : IsPrimitiveRoot z 5) (cases : E = 4 ∨ E = 8) :
    ¬Uniform K 5 5 E := by
  have odd : Odd 5 := ⟨2,rfl⟩
  have sf : Squarefree 5 := Nat.prime_five.prime.squarefree
  rintro ⟨C, h⟩
  rcases cases with rfl|rfl
  · have eq := (h 1 ⟨0,rfl⟩ (by decide) 1 (by decide) (by decide) (by decide)).trans
      (h 1 ⟨0,rfl⟩ (by decide) 2 (by decide) (by decide) (by decide)).symm
    change g 5 4 K 2 + g 5 4 K 4 = g 5 4 K 3 + g 5 4 K 2 at eq
    rw [add_comm] at eq
    exact clash hz odd sf (by decide) (E := 4) (by decide) 4 (by decide) (add_right_cancel eq)
  · have eq := (h 1 ⟨0,rfl⟩ (by decide) 1 (by decide) (by decide) (by decide)).trans
      (h 1 ⟨0,rfl⟩ (by decide) 3 (by decide) (by decide) (by decide)).symm
    change g 5 8 K 2 + g 5 8 K 4 = g 5 8 K 4 + g 5 8 K 0 at eq
    rw [add_comm] at eq
    exact clash hz odd sf (by decide) (E := 8) (by decide) 2 (by decide) (add_left_cancel eq)

theorem fifteen (hz : IsPrimitiveRoot z 15) (cases : E = 4 ∨ E = 8 ∨ E = 16) :
    ¬Uniform K 15 5 E := by
  have odd : Odd 15 := ⟨7,rfl⟩
  have sf : Squarefree 15 := (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr
    ⟨Nat.prime_three.prime.squarefree,Nat.prime_five.prime.squarefree⟩
  rintro ⟨C, h⟩
  rcases cases with rfl|rfl|rfl
  · have eq := (h 1 ⟨0,rfl⟩ (by decide) 1 (by decide) (by decide) (by decide)).trans
      (h 1 ⟨0,rfl⟩ (by decide) 2 (by decide) (by decide) (by decide)).symm
    change g 15 4 K 4 + g 15 4 K 10 = g 15 4 K 7 + g 15 4 K 4 at eq
    rw [add_comm] at eq
    have a : g 15 4 K 10 = g 15 4 K 14 := same hz odd sf (by decide) (by decide) 10 (by decide)
    have b : g 15 4 K 3 = g 15 4 K 7 := same hz odd sf (by decide) (by decide) 3 (by decide)
    exact clash hz odd sf (by decide) (E := 4) (by decide) 14 (by decide)
      (a.symm.trans ((add_right_cancel eq).trans b.symm))
  · have eq := (h 1 ⟨0,rfl⟩ (by decide) 1 (by decide) (by decide) (by decide)).trans
      (h 1 ⟨0,rfl⟩ (by decide) 3 (by decide) (by decide) (by decide)).symm
    change g 15 8 K 4 + g 15 8 K 10 = g 15 8 K 10 + g 15 8 K 13 at eq
    rw [add_comm] at eq
    have a : g 15 8 K 12 = g 15 8 K 5 := same hz odd sf (by decide) (by decide) 12 (by decide)
    have b : g 15 8 K 5 = g 15 8 K 13 := same hz odd sf (by decide) (by decide) 5 (by decide)
    exact clash hz odd sf (by decide) (E := 8) (by decide) 4 (by decide)
      ((add_left_cancel eq).trans (a.trans b).symm)
  · have eq := (h 3 ⟨1,rfl⟩ (by decide) 2 (by decide) (by decide) (by decide)).trans
      (h 11 ⟨5,rfl⟩ (by decide) 3 (by decide) (by decide) (by decide)).symm
    change g 15 16 K 9 + g 15 16 K 6 = g 15 16 K 5 + g 15 16 K 8 at eq
    have a : g 15 16 K 5 = g 15 16 K 6 := same hz odd sf (by decide) (by decide) 5 (by decide)
    rw [a,add_comm] at eq
    exact clash hz odd sf (by decide) (E := 16) (by decide) 8 (by decide)
      (add_left_cancel eq).symm

/-- In (9) compare k = 3 and k = 15. -/
theorem pure (hz : IsPrimitiveRoot z 3) {C : K}
    (h : ∀ k, Odd k → k < 16 → g 3 16 K k + g 3 16 K (third 16 k) = C) : False := by
  have eq := (h 3 ⟨1,rfl⟩ (by decide)).trans (h 15 ⟨7,rfl⟩ (by decide)).symm
  have a : third 16 3 = 1 := third_triple (E:=16) (h:=1) (by decide) (by decide)
  have b : third 16 15 = 5 := third_triple (E:=16) (h:=5) (by decide) (by decide)
  rw [a,b,← period K 3 16 3,← period K 3 16 15,← period K 3 16 5] at eq
  change g 3 16 K 0 + g 3 16 K 1 = g 3 16 K 0 + g 3 16 K 2 at eq
  have sf : Squarefree 3 := Nat.prime_three.prime.squarefree
  exact clash hz ⟨1,rfl⟩ sf (by decide) (E := 16) (by decide) 1 (by decide) (add_left_cancel eq)

/-- The full j-dependent test implies the j = 1 input of bound_two. -/
theorem under_two (hz : IsPrimitiveRoot z M) (odd : Odd M) (hn : 1 < N)
    (div : N ∣ M) {b : ℕ} (power : E = 2^b) (h : Uniform K M N E) :
    E < 2*M := by
  obtain ⟨C,constant⟩ := h
  apply bound_two hz odd hn div power (C := C)
  intro k ok lk
  have eq := constant k ok lk 1 (by decide) hn (by simp)
  simpa only [bit_eq,one_mul,weight] using eq

/-- M is 3 at the pure dyadic indices and lcm(N,D₀) otherwise. -/
def conductor (N D₀ : ℕ) := if N = 1 then 3 else Nat.lcm N D₀

/-- Both branches of §6 with all allowed j rather than just j = 1. -/
def Required (K : Type*) [Field K] (M N E : ℕ) : Prop :=
  if N = 1 then ∃ C : K, ∀ k, Odd k → k < E →
    g M E K k + g M E K (third E k) = C
  else Uniform K M N E

theorem tiny_power {b : ℕ} (power : E = 2^b) (lo : 2 < E) (hi : E < 30) :
    E = 4 ∨ E = 8 ∨ E = 16 := by
  have low : 1 < b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (show 2^1 < 2^b by rwa [pow_one,← power])
  have high : b < 5 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (show 2^b < 2^5 by rw [← power]; omega)
  have cases : b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases cases with rfl|rfl|rfl <;> simp [power]

/-- No large-E hypothesis is needed. The general frequency estimate first
restricts E to the small table. The single condition EN > 12 corresponds
to n > 12 for odd q and n > 24 for even q. -/
theorem tiny {D₀ b : ℕ} (hn : N = 1 ∨ N = 3 ∨ N = 5) (hd : D₀ = 1 ∨ D₀ = 3)
    (hz : IsPrimitiveRoot z (conductor N D₀)) (power : E = 2^b) (lo : 12 < E*N) :
    ¬Required K (conductor N D₀) N E := by
  intro test
  rcases hn with rfl|rfl|rfl
  · change IsPrimitiveRoot z 3 at hz
    rw [Required,if_pos rfl] at test
    obtain ⟨C,h⟩ := test
    have hi := bound_six hz ⟨1,rfl⟩ (by decide) power h
    have eq : E = 16 := by
      have := tiny_power power (by omega) (by omega)
      omega
    rw [eq] at h
    exact pure hz h
  · have mev : conductor 3 D₀ = 3 := by rcases hd with rfl|rfl <;> decide
    rw [mev] at hz
    rw [mev,Required,if_neg (by decide)] at test
    have hi := under_two hz ⟨1,rfl⟩ (by decide) (by decide) power test
    have := tiny_power power (by omega) (by omega)
    omega
  · rw [Required,if_neg (by decide)] at test
    rcases hd with rfl|rfl
    · rw [show conductor 5 1 = 5 by decide] at hz test
      have hi := under_two hz ⟨2,rfl⟩ (by decide) (by decide) power test
      have := tiny_power power (by omega) (by omega)
      exact five hz (by omega) test
    · rw [show conductor 5 3 = 15 by decide] at hz test
      have hi := under_two hz ⟨7,rfl⟩ (by decide) (by decide) power test
      exact fifteen hz (tiny_power power (by omega) (by omega)) test

#print axioms powers
#print axioms period
#print axioms edge
#print axioms bit_eq
#print axioms five
#print axioms fifteen
#print axioms pure
#print axioms under_two
#print axioms tiny_power
#print axioms tiny
end FirstPrimes.FiniteTwo
