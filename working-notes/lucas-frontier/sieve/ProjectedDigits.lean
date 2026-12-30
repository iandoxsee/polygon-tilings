import RelativeIndex

/-!
From the digit rank count and arithmetic input to recognition of moving squares.
The proof uses only abstract groups. Ian Doxsee used Astra 6.3 extensively.
-/
namespace FirstPrimes.OddOrbit
open Function
variable {U V W Y A B A₀ B₀ : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [AddCommGroup Y] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup A₀] [AddCommGroup B₀] {r : ℕ}

/-- U denotes unit square classes in K. A denotes the two-primary part of
units modulo circular units, Y its quotient by doubles. The reduction of a
projected circular unit in Y is trivial. -/
theorem projected_doubles
    (σ : A →+ A) (τ : U →+ U) (γ : Y →+ Y)
    (π : A →+ Y) (πeq : ∀ x, π (σ x) = γ (π x))
    (ker : ∀ x, π x=0 → ∃ z, x=z+z)
    (red : U →+ Y) (onto : Surjective red)
    (redeq : ∀ y, red (τ y) = γ (red y))
    (span : ∀ y, red (y - τ y) = 0) :
    ∀ x, ∃ z, x - σ x = z+z := by
  intro x
  obtain ⟨y,hy⟩ := onto (π x)
  apply ker
  rw [map_sub, πeq, ← hy, ← redeq, ← map_sub, span]

def DigitCriterion (s : V →+ V) (r : ℕ) (L : V →+ W) : Prop :=
  ∀ v, orbit s r v = 0 → L v=0 → v=0

/-- Relative index lemma. Arithmetic identifications and the count are
hypotheses. In particular no hypothesis on the parity of either class
number is used. V is the group of square classes with even valuations.
B₀ and B are the two-primary class groups below and above. -/
theorem relative_kernel [Finite U] [Fintype A] [Fintype A₀] [Fintype B] [Fintype B₀]
    (hr : Odd r)
    (s : V →+ V) (per : ∀ x, s^[r] x=x) (two : ∀ v : V, v+v=0)
    (τ : U →+ U) (inc : U →+ V) (equiv : ∀ x, s (inc x) = inc (τ x))
    (L : V →+ W) (S : Set U)
    (sub : S ⊆ Set.range (fun u => u - τ u))
    (rank : Nat.card U ≤ (L.comp inc '' S).ncard * Nat.card (AddMonoidHom.id U - τ).ker)
    (σ : A →+ A) (γ : Y →+ Y)
    (π : A →+ Y) (πeq : ∀ x, π (σ x) = γ (π x))
    (ker : ∀ x, π x=0 → ∃ z, x=z+z)
    (red : U →+ Y) (onto : Surjective red)
    (redeq : ∀ y, red (τ y) = γ (red y))
    (circ : ∀ y ∈ S, red y = 0)
    (i : A₀ →+ A) (expA : ∃ n : ℕ, ∀ x : A, (2^n : ℕ) • x = 0)
    (normA : ∀ x, ∃ y, orbit σ r x = i y)
    (index : Fintype.card B * Fintype.card A₀ ≤ Fintype.card A * Fintype.card B₀)
    (j : B₀ →+ B) (N : B →+ B₀)
    (expB : ∃ n : ℕ, ∀ x : B₀, (2^n : ℕ) • x = 0)
    (normB : ∀ x, N (j x) = r • x)
    (cl : V →+ B)
    (invariant : ∀ v, N (cl (s v)) = N (cl v))
    (unit : ∀ v, cl v=0 → ∃ u, inc u=v) :
    DigitCriterion s r L := by
  have ⟨gen,inj⟩ := rank_test τ (L.comp inc) S sub rank
  have mem (y : U) : y - τ y ∈ S := by rw [gen]; exact ⟨y,rfl⟩
  have diff := projected_doubles σ τ γ π πeq ker red onto redeq (fun y => circ _ (mem y))
  have ci := class_transfer hr index i (units_onto hr σ i expA normA diff)
    j N expB normB
  intro v hv hd
  obtain ⟨u,hu⟩ := moving_unit hr s τ per two inc equiv cl N ci invariant unit v hv
  have m0 : (0 : U) ∈ S := by simpa using mem 0
  have eq : u - τ u = 0 := inj (mem u) m0 (by rw [AddMonoidHom.comp_apply, hu, hd, map_zero])
  rw [← hu, eq, map_zero]

end FirstPrimes.OddOrbit
