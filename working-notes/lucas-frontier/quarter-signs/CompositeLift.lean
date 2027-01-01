import MinusRank

namespace Granville

/-- The index-two norm calculation for a composite conductor.
The arithmetic facts about ideals and the norm image are hypotheses. -/
theorem compositeMinusRank {C A V : Type} [AddCommGroup C] [AddCommGroup A]
    [AddCommGroup V] [Finite C] [Finite A] [Finite V] (j : C →+ A) (f : A →+ V)
    (inj : Function.Injective j) (zero : ∀ x, f (j x) = 0) {r v h u : ℕ}
    (rank : Nat.card V = 2^r) (idx : Nat.card V ∣ 2 * Nat.card f.range)
    (rel : Nat.card A = Nat.card C * h) (fac : h = 2^v * u) (odd : Odd u) :
    r ≤ v+1 := by
  have dv := minusDvd j f.rangeRestrict inj f.rangeRestrict_surjective
    (fun x => Subtype.ext (zero x))
  rw [rel] at dv
  have d := dvd_trans idx (Nat.mul_dvd_mul_left 2
    ((Nat.mul_dvd_mul_iff_left Nat.card_pos).mp dv))
  rw [rank, fac, ← mul_assoc, mul_comm 2, ← pow_succ] at d
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ((odd.coprime_two_left.pow_left r).dvd_of_dvd_mul_right d)

/-- A possible index correction has a large prime factor. -/
theorem relativePrimeLarge {m q : ℕ} (hm : Odd m) (hq : Odd q)
    (co : m ≠ q) (big : 3 < q) (cut : m ≤ q+1) :
    m*q < q^2 := by
  obtain ⟨i, hi⟩ := hm
  obtain ⟨j, hj⟩ := hq
  rw [sq]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

/-- After killing the root of unity twists by a common power, no
smaller Laurent exponent can hit either target. The element g denotes
the same common power of the Lucas ratio. -/
theorem twistedDisjoint {G : Type} [Group G] {x g : G} {k b : ℕ}
    (inf : ∀ n : ℕ, 0 < n → g^n ≠ 1)
    (top : x^b = g) (small : k < b) : x^k ≠ g ∧ x^k ≠ g⁻¹ := by
  have free : ∀ n : ℕ, 0 < n → x^n ≠ 1 := by
    intro n hn e
    apply inf n hn
    rw [← top, ← pow_mul, Nat.mul_comm, pow_mul, e, one_pow]
  constructor
  · intro h
    apply free (b-k) (by omega)
    apply mul_left_cancel (a := x^k)
    rw [← pow_add, Nat.add_sub_of_le small.le, mul_one, top, h]
  · intro h
    apply free (b+k) (by omega)
    rw [pow_add, top, h, mul_inv_cancel]

/-- Restricting an elementary binary class group to the CM field
kills a nonzero class. The remaining rank is at most r-1. -/
theorem restrictionLoss {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Finite V] (f : V →+ W) (x : V) (nx : x ≠ 0) (kill : f x = 0)
    {r : ℕ} (rank : Nat.card V = 2^r) : 2 * Nat.card f.range ≤ 2^r := by
  have : Nontrivial f.ker := ⟨⟨⟨x, AddMonoidHom.mem_ker.mpr kill⟩, 0,
      fun h => nx (congrArg Subtype.val h)⟩⟩
  let _ := Fintype.ofFinite f.ker
  have big : 1 < Nat.card f.ker := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have q := Nat.card_congr
    (QuotientAddGroup.quotientKerEquivOfSurjective f.rangeRestrict
      f.rangeRestrict_surjective).toEquiv
  rw [← rank, f.rangeRestrict.ker.card_eq_card_quotient_mul_card_addSubgroup, q, mul_comm]
  apply Nat.mul_le_mul_left
  have ke : f.rangeRestrict.ker = f.ker := by
    ext z
    simp [AddMonoidHom.mem_ker]
  rw [ke]
  exact big

#print axioms restrictionLoss
#print axioms twistedDisjoint
#print axioms compositeMinusRank
#print axioms relativePrimeLarge
end Granville
