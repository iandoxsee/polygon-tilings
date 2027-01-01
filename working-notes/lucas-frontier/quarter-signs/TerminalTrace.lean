import JointRadical
import Mathlib.Data.Fintype.Pigeonhole

namespace Granville.TerminalTrace

/-- A map to f bits from a group of order 2^f cannot have a nonzero
    kernel vector and hit every coordinate vector. -/
theorem forbidden {A I : Type*} [AddCommGroup A] [Fintype A]
    [Fintype I] [DecidableEq I] (size : Fintype.card A = 2 ^ Fintype.card I)
    (L : I → A →+ ZMod 2) (x : I → A)
    (delta : ∀ i j, L i (x j) = if i = j then 1 else 0)
    (y : A) (nz : y ≠ 0) (zero : ∀ i, L i y = 0) : False := by
  classical
  let F : A → I → ZMod 2 := fun a i => L i a
  have sur : Function.Surjective F := by
    intro v
    refine ⟨∑ j, (v j).val • x j, ?_⟩
    funext i
    change L i _ = v i
    simp [map_sum, map_nsmul, delta, nsmul_eq_mul]
  have inj : Function.Injective F :=
    (Fintype.bijective_iff_surjective_and_card F).mpr
      ⟨sur, by rw [size, Fintype.card_fun, ZMod.card]⟩ |>.1
  exact nz (inj (by funext i; exact (zero i).trans (map_zero _).symm))

/-- One nonzero corner along each position of a Frobenius orbit
    forces detection by a disjoint quartet. -/
theorem orbitBlock {A I : Type*} [AddCommGroup A] [Fintype A]
    [Fintype I] [DecidableEq I] (size : Fintype.card A = 2 ^ Fintype.card I)
    (B : A → A →+ ZMod 2) (a : I → A) (b c d : A)
    (hne : b ≠ c)
    (diag : ∀ i, B (a i - d) (a i - b) = 1)
    (off : ∀ i j, i ≠ j → B (a i - d) (a j - b) = 0)
    (rest : ∀ i, B (a i - d) (c-b) = 0) : False := by
  apply forbidden size (fun i => B (a i - d)) (fun j => a j - b) _ (c-b)
    (sub_ne_zero.mpr hne.symm) rest
  intro i j
  by_cases eq : i = j
  · subst j; simp [diag]
  · simp [eq, off i j eq]

/-- The size of a totally isotropic subgroup for a perfect pairing
    is at most the square root of the ambient size. -/
theorem isotropic {A : Type*} [AddCommGroup A] [Finite A]
    (U K : AddSubgroup A) (orth : U ≤ K)
    (perfect : Nat.card (A ⧸ K) = Nat.card U) :
    Nat.card U ^ 2 ≤ Nat.card A := by
  have le : Nat.card U ≤ Nat.card K :=
    Nat.card_le_card_of_injective (AddSubgroup.inclusion orth)
      (AddSubgroup.inclusion_injective orth)
  rw [K.card_eq_card_quotient_mul_card_addSubgroup, perfect, pow_two]
  exact Nat.mul_le_mul_left _ le


section
variable {R : Type*} [CommRing R] [CharP R 2]

def coeff (x y z : R) :=
  x+y+z+(x+y)*(y+z)+(y+z)*(z+x)+(z+x)*(x+y)

/-- Only a disjoint-pair product remains modulo the AS image. -/
theorem third (x y z w : R) :
    coeff x y z + coeff x y w =
      (z+w)^2 + (z+w) + (x+y)*(z+w) := by
  unfold coeff
  have two : (2:R) = 0 := CharP.cast_eq_zero R 2
  linear_combination (x+y+x^2+y^2+3*x*y+x*z+y*z+x*w+y*w-z*w)*two

omit [CharP R 2] in
/-- Equality of corner pairings when replacing a spectator. -/
theorem spectator (B : R →+ R) (x y z : R)
    (off : B (y-z) = 0) : B (x-y) = B (x-z) := by
  rw [map_sub] at off
  rw [map_sub, map_sub, sub_eq_zero.mp off]
end

#print axioms third
#print axioms spectator

#print axioms forbidden
#print axioms orbitBlock
#print axioms isotropic
end Granville.TerminalTrace
