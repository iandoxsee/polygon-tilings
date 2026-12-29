import FixedInertia

/-! Explicit dimension contradictions. The integer parameters C, D in the
linear bound may depend on the odd part of the conductor. -/
namespace FirstPrimes.FixedOdd
open Module

/-- From k = 7 onward, the dyadic lower bound dominates (k+4)². -/
theorem quadratic (k : ℕ) (hk : 7 ≤ k) : (k+4)*(k+4) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    have e := Nat.mul_le_mul_right (k+4) (show 4 ≤ k+4 by omega)
    rw [pow_succ]
    simp only [Nat.mul_succ,
      Nat.succ_mul, Nat.mul_comm 4 k] at *
    omega

variable {G H V : Type*} [Group G] [Group H] [AddCommGroup V]
    [DistribMulAction G V] [DistribMulAction H V] [SMulCommClass H G V]
    [Module (ZMod 2) V] [Finite V]

/-- If b=k+4, an element of order 2^(b-2) and an upper bound Cb+D
on the dimension together force b ≤ max(10, C+D). -/
theorem Classes.dyadic_ceiling (A : Classes G V) (g : G) {k C D : ℕ}
    (ord : orderOf g = 2^(k+2))
    (linear : finrank (ZMod 2) V ≤ C*(k+4)+D) :
    k+4 ≤ max 10 (C+D) := by
  by_contra! bad
  have low := quadratic k (by omega)
  have high := A.dyadic g ord
  have e := Nat.mul_lt_mul_of_pos_right (show C+D < k+4 by omega) (show 0<k+4 by omega)
  have f := Nat.mul_le_mul_left D (show 1 ≤ k+4 by omega)
  rw [Nat.add_mul] at e
  rw [Nat.mul_one] at f
  omega

/-- Apply the inertia estimate to a space A' of the same dimension
as the fixed space, as for a finite elementary abelian group and its dual. -/
theorem Classes.odd_ceiling (A : Classes G V) (two : IsPGroup 2 H)
    {p k r d : ℕ} (prime : p.Prime) (odd : Odd p)
    (g : G) (ord : orderOf g = p^(k+1))
    {A' : Type*} [AddCommGroup A'] [Module (ZMod 2) A'] [Finite A']
    (v : Fin 2 × Fin d → A')
    (eq : finrank (ZMod 2) (fixed H V) = finrank (ZMod 2) A')
    (small : finrank (ZMod 2) (A' ⧸ Submodule.span (ZMod 2) (Set.range v)) ≤ r) :
    p^(k+1) < 2^(r+2*d) := by
  have o := A.prime_power two prime odd g ord
  rw [eq] at o
  exact lt_of_lt_of_le o (Nat.pow_le_pow_right (by decide) (inertia_bound v small))

#print axioms quadratic
#print axioms Classes.dyadic_ceiling
#print axioms Classes.odd_ceiling
end FirstPrimes.FixedOdd
