import OrbitDescent

namespace FirstPrimes.OddOrbit

/-- An exceptional place invariant under the automorphism has even
valuation on each scalar difference, before restricting the target to
classes of everywhere even valuations. -/
theorem fixed_place {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    {r : ℕ} (hr : Odd r) (s : V →+ V) (per : ∀ x, s^[r] x=x)
    (two : ∀ x : V, x+x=0) {a : Bool → ℕ → V}
    (lab : Labels s r a) (v : V →+ W) (invariant : ∀ x, v (s x) = v x)
    (b c : Bool) (i j : ℕ) : v (a b i - a c j) = 0 := by
  have hm := labels_moving hr s per two lab b c i j
  obtain ⟨w,hw⟩ := (moving_iff hr s per two _).mp hm
  rw [← hw,map_sub,invariant,sub_self]

/-- The odd hypothesis matters. For two even cycles the fixed labels
modulo the diagonal need not vanish. An explicit example with any
nonzero bit in an elementary two-group. -/
theorem even_cycles_obstruction {V : Type*} [AddCommGroup V]
    {r : ℕ} (hr : Even r) (x : V) (hx : x ≠ 0) (two : x+x=0) :
    ∃ a : Bool → ℕ → V, Labels (AddMonoidHom.id V) r a ∧ a true 0 ≠ a false 0 := by
  refine ⟨fun b _ => if b then x else 0, ⟨fun _ => rfl, ?_, fun _ _ _ _ => rfl⟩, ?_⟩
  · obtain ⟨k,rfl⟩ := hr
    simp only [if_true, Bool.false_eq_true, if_false, Finset.sum_const, Finset.card_range,
      smul_zero, add_zero, add_smul]
    rw [← smul_add, two, smul_zero]
  · exact hx

/-- A dimension count in elementary two-groups is enough for the
cardinality hypothesis used in the rank test. -/
theorem rank_by_dimensions {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (σ : U →+ U) (L : U →+ V) (S : Set U) (d k : ℕ) (le : k ≤ d)
    (hd : Nat.card U = 2^d)
    (hk : 2^k ≤ Nat.card (AddMonoidHom.id U - σ).ker)
    (hs : 2^(d-k) ≤ (L '' S).ncard) :
    Nat.card U ≤ (L '' S).ncard * Nat.card (AddMonoidHom.id U - σ).ker := by
  refine le_trans ?_ (Nat.mul_le_mul hs hk)
  rw [hd, ← pow_add, Nat.sub_add_cancel le]

#print axioms labels_moving
#print axioms invariant_half
#print axioms fixed_torsion_zero
#print axioms half_unique
#print axioms weighted
#print axioms moving_iff
#print axioms rank_test
#print axioms units_onto
#print axioms class_transfer
#print axioms moving_unit
#print axioms relative_kernel
#print axioms fixed_half_of_digits
#print axioms synchronize
#print axioms exclude_half
#print axioms orbit_descent
#print axioms fixed_place
#print axioms even_cycles_obstruction
#print axioms rank_by_dimensions

#check relative_kernel
#check KummerInput.mk
#check fixed_half_of_digits
#check orbit_descent

end FirstPrimes.OddOrbit
