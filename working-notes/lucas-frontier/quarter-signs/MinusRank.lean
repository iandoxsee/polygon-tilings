import BranchOverlap
import LocalDimension
namespace Granville

variable {C A V : Type} [AddCommGroup C] [AddCommGroup A] [AddCommGroup V]


/-- Abstract class-group calculation. j extends ideals, f is norm followed by
    narrow reduction modulo doubles. Their arithmetic properties are hypotheses. -/
theorem minusDvd (j : C →+ A) (f : A →+ V)
    (inj : Function.Injective j) (sur : Function.Surjective f)
    (zero : ∀ x, f (j x) = 0) :
    Nat.card C * Nat.card V ∣ Nat.card A := by
  have le : j.range ≤ f.ker := by
    intro y hy
    obtain ⟨x,rfl⟩ := AddMonoidHom.mem_range.mp hy
    exact AddMonoidHom.mem_ker.mpr (zero x)
  have eq : Nat.card C = Nat.card j.range := Nat.card_congr
    (Equiv.ofBijective j.rangeRestrict
      ⟨fun _ _ h => inj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩)
  have q := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f sur).toEquiv
  rw [f.ker.card_eq_card_quotient_mul_card_addSubgroup, q, eq, mul_comm]
  exact Nat.mul_dvd_mul_left _ (AddSubgroup.card_dvd_of_le le)

theorem minusRank [Finite C] (j : C →+ A) (f : A →+ V)
    (inj : Function.Injective j) (sur : Function.Surjective f)
    (zero : ∀ x, f (j x) = 0) {r v h u : ℕ}
    (rank : Nat.card V = 2^r) (rel : Nat.card A = Nat.card C * h)
    (fac : h = 2^v * u) (odd : Odd u) : r ≤ v := by
  have dv := minusDvd j f inj sur zero
  rw [rank, rel, fac] at dv
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ((odd.coprime_two_left.pow_left r).dvd_of_dvd_mul_right
      ((Nat.mul_dvd_mul_iff_left Nat.card_pos).mp dv))

/-- A test forcing more than v+1 independent labels cannot hold at failure.
    W can include the extra parity bit. -/
theorem minusLocal {W : Type} [AddCommGroup W] [Fintype W]
    (labels : ℕ → W) (two : ∀ x : W, x + x = 0)
    (I T : Finset ℕ) (F : Finset ℕ → ℕ → ℤ) (cost : ℤ)
    (bound : ∀ J ⊆ I, J.Nonempty → ∑ x ∈ T, F J x ≤ cost)
    (square : ∀ J ⊆ I, (∑ i ∈ J, labels i) = 0 → ∀ x ∈ T, F J x = 0 ∨ F J x = 1)
    (few : ∀ J ⊆ I, cost + (T.filter (fun x => F J x = 0)).card < (T.card:ℤ))
    {r v : ℕ} (size : Fintype.card W ≤ 2^(r+1)) (cap : r ≤ v) : I.card ≤ v+1 := by
  have a := (localDimension labels two I T F cost bound square few).trans size
  exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a).trans
    (Nat.add_le_add_right cap 1)

#print axioms minusDvd
#print axioms minusRank
#print axioms minusLocal
end Granville
