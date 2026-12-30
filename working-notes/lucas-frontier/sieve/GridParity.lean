import FirstPrimes.QuarterObstruction

/-!
The last counting step in separated-grid.md. Work in an arbitrary additive
group, in particular ZMod 2. The geometric estimates are inputs.
-/
namespace GridParity
open Finset

variable {X I : Type*} [DecidableEq X]

theorem cover_bound (S : Finset I) (bad : I → Finset X) (L C : ℕ)
    (bound : ∀ i ∈ S, (bad i).card * L ≤ C) :
    (S.biUnion bad).card * L ≤ S.card * C := by
  calc
    _ ≤ (∑ i ∈ S, (bad i).card) * L :=
      Nat.mul_le_mul_right L Finset.card_biUnion_le
    _ = ∑ i ∈ S, (bad i).card * L := Finset.sum_mul ..
    _ ≤ ∑ _i ∈ S, C := Finset.sum_le_sum bound
    _ = _ := by simp

/-- J consists of the candidates at one boundary. The distinguished
multiplier changes everywhere on J outside the excluded set. Every
other change is contained in a small set, possibly empty. -/
theorem isolate {G : Type*} [AddCommGroup G]
    (S : Finset I) (t : I) (ht : t ∈ S)
    (J excluded : Finset X) (hits : I → Finset X)
    (before after : X → I → G) (k L : ℕ)
    (size : 4 * k + 12 * S.card < L) (nonempty : 0 < J.card)
    (lost : excluded.card * L ≤ 4 * k * J.card)
    (small : ∀ i ∈ S, (hits i).card * L ≤ 12 * J.card)
    (moves : ∀ x ∈ J, x ∉ excluded → after x t ≠ before x t)
    (others : ∀ x ∈ J, x ∉ excluded → ∀ i ∈ S, i ≠ t →
      after x i ≠ before x i → x ∈ hits i) :
    ∃ x ∈ J, x ∉ excluded ∧
      (∑ i ∈ S, after x i) ≠ ∑ i ∈ S, before x i := by
  have few : (excluded ∪ S.biUnion hits).card * L < J.card * L := by
    calc
      _ ≤ (excluded.card + (S.biUnion hits).card) * L :=
        Nat.mul_le_mul_right L (Finset.card_union_le ..)
      _ ≤ 4 * k * J.card + S.card * (12 * J.card) := by
        rw [Nat.add_mul]
        exact Nat.add_le_add lost (cover_bound S hits L _ small)
      _ = (4 * k + 12 * S.card) * J.card := by ring
      _ < L * J.card := Nat.mul_lt_mul_of_pos_right size nonempty
      _ = _ := Nat.mul_comm ..
  obtain ⟨x, hx, safe⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Nat.lt_of_mul_lt_mul_right few)
  have ok : x ∉ excluded := fun h => safe (Finset.mem_union_left _ h)
  refine ⟨x, hx, ok, ?_⟩
  intro eq
  have zero := sub_eq_zero.mpr eq
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem t ht] at zero
  · exact moves x hx ok (sub_eq_zero.mp zero)
  · intro i hi ne
    apply sub_eq_zero.mpr
    by_contra h
    exact safe (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, hi, others x hx ok i hi ne h⟩))

#print axioms isolate
private theorem near {a b q : ℕ} (hq : 0 < q) (e : a / q = b / q) :
    a < b + q := by
  have h := Nat.lt_mul_div_succ a hq
  rw [e, Nat.mul_add, Nat.mul_one, Nat.mul_comm q (b / q)] at h
  exact lt_of_lt_of_le h (Nat.add_le_add_right (Nat.div_mul_le_self b q) q)

/-- The simultaneous approximation in §4, with N = B L and one
representative of each q-coordinate up to sign. The differences of the
two residues already have magnitude strictly below q / N over the reals. -/
theorem simultaneous {q N r : ℕ} (hq : 0 < q) (hN : 0 < N) (h : N ^ r < q)
    (t : Fin r → ℕ) :
    ∃ x y : Fin q, x ≠ y ∧ ∀ i : Fin r,
      ((t i * x.val) % q) * N < ((t i * y.val) % q) * N + q ∧
      ((t i * y.val) % q) * N < ((t i * x.val) % q) * N + q := by
  let box : Fin q → Fin r → Fin N := fun x i =>
    ⟨((t i * x.val) % q) * N / q, by
      apply (Nat.div_lt_iff_lt_mul hq).mpr
      rw [Nat.mul_comm N q]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hq) hN⟩
  obtain ⟨x, y, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt box
    (by simpa only [Fintype.card_fun, Fintype.card_fin] using h)
  refine ⟨x, y, ne, fun i => ?_⟩
  have e := congrArg Fin.val (congrFun eq i)
  exact ⟨near hq e, near hq e.symm⟩

#print axioms simultaneous
end GridParity
