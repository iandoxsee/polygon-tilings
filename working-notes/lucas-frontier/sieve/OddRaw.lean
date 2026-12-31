import LargeTwo

/-! At the full odd level, reindexing by dyadic powers turns the
unsimplified constant sum into T(a)+T(ba). If b=2 two adjacent
equalities give T(a)+T(4a)=0.

Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.OddRaw
open Finset
variable {K : Type*} [Field K] [CharP K 2] {M D N j : ℕ}

noncomputable def T (K : Type*) [Field K] (M i : ℕ) := LargeTwo.g M 1 K (i+1)

/-- A common trace value at every unit index. The exponent s is a
power of two, and b is either two or four. -/
def Raw (K : Type*) [Field K] (M D N : ℕ) : Prop :=
  ∃ s k b : ℕ, s = 2^k ∧ (b = 2 ∨ b = 4) ∧ ∃ C : K, ∀ j : ℕ, j.Coprime N →
    ∑ t ∈ primitiveRoots M K, t^(D*j) * (t^s/(1+t^s) + t^(s*b)/(1+t^(s*b))) = C

/- The inverse map on these roots raises to (M+1)/2. -/
omit [CharP K 2] in
theorem square_perm (odd : Odd M) (F : K → K) :
    ∑ t ∈ primitiveRoots M K, F (t^2) = ∑ t ∈ primitiveRoots M K, F t := by
  have halfCop : ((M+1)/2).Coprime M := by
    have d : (M+1)/2 ∣ M+1 := ⟨2, by have := Nat.odd_iff.mp odd; omega⟩
    exact Nat.Coprime.of_dvd_left d (by simp)
  have inv (t : K) (ht : t ∈ primitiveRoots M K) : (t^((M+1)/2))^2 = t := by
    simpa only [one_mul,pow_one] using
      LargeTwo.half_square (isPrimitiveRoot_of_mem_primitiveRoots ht) odd 1
  refine sum_nbij' (fun t => t^2) (fun t => t^((M+1)/2)) ?_ ?_ ?_ inv ?_
  · intro t ht
    exact (mem_primitiveRoots odd.pos).mpr
      ((isPrimitiveRoot_of_mem_primitiveRoots ht).pow_of_coprime 2 (Nat.coprime_two_left.mpr odd))
  · intro t ht
    exact (mem_primitiveRoots odd.pos).mpr
      ((isPrimitiveRoot_of_mem_primitiveRoots ht).pow_of_coprime _ halfCop)
  · intro t ht
    dsimp only
    rw [← pow_mul, pow_mul',inv t ht]
  · intro _ _
    rfl

omit [CharP K 2] in
theorem dyadic_perm (odd : Odd M) (F : K → K) (k : ℕ) :
    ∑ t ∈ primitiveRoots M K, F (t^(2^k)) = ∑ t ∈ primitiveRoots M K, F t := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ' 2 k, pow_mul]
    exact (square_perm odd (fun x => F (x^(2^k)))).trans ih

omit [CharP K 2] in
theorem scale (K : Type*) [Field K] (odd : Odd M) (i : ℕ)
    {s k : ℕ} (power : s = 2^k) :
    ∑ t ∈ primitiveRoots M K, t^(s*i) * (t^s/(1+t^s)) = T K M i := by
  subst s
  refine Eq.trans ?_ (dyadic_perm odd (fun t : K => t^(i+1)/(1+t^1)) k)
  apply sum_congr rfl
  intro t _
  dsimp only
  rw [pow_mul,pow_succ,pow_one, mul_div_assoc]

/- Scaling j by s b makes both exponents cancel at once. -/
omit [CharP K 2] in
theorem pull (om : Odd M) (on : Odd N) {s k b : ℕ} (power : s = 2^k)
    (step : b = 2 ∨ b = 4) {C : K}
    (same : ∀ j : ℕ, j.Coprime N →
      ∑ t ∈ primitiveRoots M K, t^(D*j) * (t^s/(1+t^s) + t^(s*b)/(1+t^(s*b))) = C)
    (hj : j.Coprime N) : T K M (D*j) + T K M (b*(D*j)) = C := by
  obtain ⟨u,hu⟩ : ∃ u : ℕ, b = 2^u := by
    rcases step with rfl|rfl
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  have sb : s*b = 2^(k+u) := by rw [power,hu,pow_add]
  have cop : (s*b).Coprime N := by
    rw [sb]
    exact (Nat.coprime_two_left.mpr on).pow_left _
  have e := same _ (cop.mul_left hj)
  rw [add_comm,← scale K om (b*(D*j)) power,← scale K om (D*j) sb]
  simp only [mul_add,sum_add_distrib] at e
  rw [mul_assoc s b (D*j)]
  rwa [show D*(s*b*j) = s*b*(D*j) by ac_rfl, mul_assoc s b (D*j)] at e

theorem four_of_odd (om : Odd M) (on : Odd N) (raw : Raw K M D N)
    (hj : j.Coprime N) :
    T K M (D*j) + T K M (4*(D*j)) = T K M D + T K M (4*D) := by
  obtain ⟨s,k,b,power,step,C,same⟩ := raw
  have eq := fun {a : ℕ} (ha : a.Coprime N) => pull om on power step same ha
  rcases step with rfl|rfl
  · have zero (a : ℕ) (ha : a.Coprime N) : T K M (D*a) + T K M (4*(D*a)) = 0 := by
      have h := congrArg₂ (· + ·) (eq ha) (eq ((Nat.coprime_two_left.mpr on).mul_left ha))
      dsimp only at h
      rw [show D*(2*a) = 2*(D*a) by ac_rfl,← mul_assoc 2 2, show 2*2 = (4:ℕ) by rfl,
        CharTwo.add_self_eq_zero,add_assoc,← add_assoc (T K M (2*(D*a))),
        CharTwo.add_self_eq_zero,zero_add] at h
      exact h
    rw [zero _ hj]
    simpa only [mul_one] using (zero 1 (by simp)).symm
  · rw [eq hj]
    simpa only [mul_one] using (eq (show Nat.Coprime 1 N by simp)).symm

theorem four (om : Odd M) (on : Odd N) (_hm : 1 < M) (raw : Raw K M D N)
    (hj : j.Coprime N) :
    T K M (D*j) + T K M (4*(D*j)) = T K M D + T K M (4*D) :=
  four_of_odd om on raw hj

#print axioms square_perm
#print axioms dyadic_perm
#print axioms scale
#print axioms pull
#print axioms four_of_odd
#print axioms four
end FirstPrimes.OddRaw
