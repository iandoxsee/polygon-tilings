import OddPowerSum

/-! Trace descent from primitive D-th roots in characteristic two, §5
of split-four.md. Multiply both sides by 1 + y^D. The resulting finite
geometric sums agree coefficient by coefficient by Ramanujan's formula.
For nonsquarefree D one keeps only divisors with squarefree complement.
Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.LiftDescent

open Finset ArithmeticFunction

variable {K : Type*} [Field K] [CharP K 2] {N D : ℕ} {y w : K}

/-- After clearing the common denominator, only finitely many powers remain. -/
theorem geometric {x : K} {k : ℕ} (h : x ^ k ≠ 1) :
    (1 + x ^ k) * (1 + x)⁻¹ = ∑ j ∈ range k, x ^ j := by
  have ne : 1 + x ≠ 0 := by
    rw [add_comm, ← CharTwo.sub_eq_add, sub_ne_zero]
    intro eq
    exact h (by rw [eq, one_pow])
  rw [mul_inv_eq_iff_eq_mul₀ ne, add_comm (1 : K) x, ← CharTwo.sub_eq_add x 1, geom_sum_mul,
    CharTwo.sub_eq_add, add_comm]

/-- The d-th geometric sum indexes the multiples of d in [0,D). -/
theorem divisor_geometric (hy : y ^ D ≠ 1) (pos : 0 < D) {d : ℕ} (hd : d ∣ D) :
    (1 + y ^ D) * (1 + y ^ d)⁻¹ =
      ∑ i ∈ range D, if d ∣ i then y ^ i else 0 := by
  have dp := Nat.pos_of_dvd_of_pos hd pos
  have eq : (y ^ d) ^ (D / d) = y ^ D := by rw [← pow_mul, Nat.mul_div_cancel' hd]
  rw [← eq, geometric (eq ▸ hy), ← sum_filter]
  refine sum_bij (fun j _ => d*j) ?_ ?_ ?_ ?_
  · intro j hj
    refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right _ _⟩
    simpa only [Nat.mul_div_cancel' hd] using Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) dp
  · intro j _ k _ he
    exact Nat.eq_of_mul_eq_mul_left dp he
  · intro i hi
    obtain ⟨lt, ⟨j, rfl⟩⟩ := mem_filter.mp hi
    refine ⟨j, mem_range.mpr ((Nat.mul_lt_mul_left dp).mp ?_), rfl⟩
    rw [Nat.mul_div_cancel' hd]
    exact mem_range.mp lt
  · intro j _
    exact (pow_mul y d j).symm

/-- Each geometric coefficient is a sum over divisors. -/
theorem coefficient (hw : IsPrimitiveRoot w D) (od : Odd D) (i : ℕ) :
    (∑ t ∈ primitiveRoots D K, t ^ i) =
      ∑ d ∈ D.divisors with Squarefree (D/d), if d ∣ i then (1 : K) else 0 := by
  rw [OddPowerSum.enumerate od.pos hw, Spacing.ramanujan od.pos hw, sum_filter]
  refine sum_congr rfl ?_
  intro d hd
  have ho := (Nat.coprime_two_left.mpr od).of_dvd_right (Nat.mem_divisors.mp hd).1
  have h1 : (d : K) = 1 := by
    obtain ⟨k, eq⟩ := Nat.coprime_two_left.mp ho
    rw [eq]
    simp [two_mul, CharTwo.add_self_eq_zero]
  by_cases sf : Squarefree (D/d)
  · simp [sf, moebius_apply_of_squarefree sf, CharTwo.neg_eq, h1]
  · simp [sf, moebius_eq_zero_of_not_squarefree sf]

/-- The general version needs neither squarefreeness nor finite order of y. -/
theorem descend_general (hy : y ^ D ≠ 1) (hw : IsPrimitiveRoot w D) (od : Odd D) :
    (∑ ρ ∈ primitiveRoots D K, (1 + y*ρ)⁻¹) =
      ∑ d ∈ D.divisors with Squarefree (D/d), (1 + y ^ d)⁻¹ := by
  have ne : 1 + y ^ D ≠ 0 := by rw [add_comm, ← CharTwo.sub_eq_add, sub_ne_zero]; exact hy
  apply mul_left_cancel₀ ne
  rw [mul_sum, mul_sum]
  calc
    _ = ∑ ρ ∈ primitiveRoots D K, ∑ i ∈ range D, y ^ i * ρ ^ i := by
      refine sum_congr rfl ?_
      intro ρ hρ
      have eq : (y * ρ) ^ D = y ^ D := by
        rw [mul_pow, ((mem_primitiveRoots od.pos).mp hρ).pow_eq_one, mul_one]
      rw [← eq, geometric (eq ▸ hy)]
      simp only [mul_pow]
    _ = ∑ i ∈ range D, y ^ i * ∑ ρ ∈ primitiveRoots D K, ρ ^ i := by
      rw [sum_comm]
      simp only [mul_sum]
    _ = ∑ d ∈ D.divisors with Squarefree (D/d),
          ∑ i ∈ range D, if d ∣ i then y ^ i else 0 := by
      simp_rw [coefficient hw od, mul_sum, mul_ite, mul_one, mul_zero]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl ?_
      intro d hd
      exact (divisor_geometric hy od.pos (Nat.mem_divisors.mp (mem_filter.mp hd).1).1).symm

/-- Trace through the primitive D-th roots, including D = 1. -/
theorem descend (hy : IsPrimitiveRoot y N) (hw : IsPrimitiveRoot w D) (hn : 1 < N)
    (od : Odd D) (sf : Squarefree D) (cop : N.Coprime D) :
    (∑ ρ ∈ primitiveRoots D K, (1 + y*ρ)⁻¹) =
      ∑ d ∈ D.divisors, (1 + y ^ d)⁻¹ := by
  have ne := (hy.pow_of_coprime D cop.symm).ne_one hn
  rw [descend_general ne hw od]
  have all : D.divisors.filter (fun d => Squarefree (D/d)) = D.divisors :=
    filter_true_of_mem (fun _ hd => sf.squarefree_of_dvd
      (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1))
  rw [all]

#print axioms geometric
#print axioms divisor_geometric
#print axioms coefficient
#print axioms descend_general
#print axioms descend

end FirstPrimes.LiftDescent
