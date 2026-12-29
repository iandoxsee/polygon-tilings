import PairGlue
import Mathlib.FieldTheory.Finite.Basic

/-! The interval operator on all unit labels. Opposite input labels have
identical columns. Their two weights therefore encode one folded weight. -/
namespace FirstPrimes.PairGlue
open LinearMap Module

abbrev UnitsAt (n : ℕ) := (ZMod n)ˣ

def band (n step a : ℕ) (v : UnitsAt n) : F :=
  let z := (v : ZMod n).val
  if a < step * min z (n-z) then 1 else 0

variable {p s : ℕ} [Fact p.Prime] [Fact s.Prime]

def splitUnits (ne : p ≠ s) : UnitsAt (p*s) ≃* UnitsAt p × UnitsAt s :=
  let co := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : s.Prime)).mpr ne
  (Units.mapEquiv (ZMod.chineseRemainder co).toMulEquiv).trans MulEquiv.prodUnits

def fstU (ne : p ≠ s) := (MonoidHom.fst (UnitsAt p) (UnitsAt s)).comp
    (splitUnits ne).toMonoidHom

def sndU (ne : p ≠ s) := (MonoidHom.snd (UnitsAt p) (UnitsAt s)).comp
    (splitUnits ne).toMonoidHom

theorem liftU (ne : p ≠ s) (z : UnitsAt p) :
    ∃ g, fstU ne g=z ∧ sndU ne g=1 := by
  obtain ⟨g,hg⟩ := (splitUnits ne).surjective (z,1)
  exact ⟨g,congrArg Prod.fst hg,congrArg Prod.snd hg⟩

theorem interval_bound (ne : p ≠ s) (a : ℕ) :
    let A := op (MonoidHom.id (UnitsAt (p*s))) (band (p*s) 1 a)
    let P := op (fstU ne) (band p s a)
    let S := op (sndU ne) (band s p a)
    finrank F (available (ker A) P) ≤ finrank F (alone (ker A) P S)+1 :=
  convolution_bound (fstU ne) (sndU ne) (liftU ne) _ _ _

/-- For any cutoff and any solution w₀ of the prescribed upper equation,
the exact criterion for the other two levels, with no invertibility assumption. -/
theorem interval_iff (ne : p ≠ s) (a : ℕ) (w₀ : UnitsAt (p*s) → F)
    (x : UnitsAt p → F) (y : UnitsAt s → F) :
    let A := op (MonoidHom.id (UnitsAt (p*s))) (band (p*s) 1 a)
    let P := op (fstU ne) (band p s a)
    let S := op (sndU ne) (band s p a)
    let dx := x - P w₀
    let dy := y - S w₀
    (∃ w, A w=A w₀ ∧ P w=x ∧ S w=y) ↔
      dx ∈ available (ker A) P ∧ dy ∈ available (ker A) S ∧
      (dx ∈ alone (ker A) P S ↔ dy ∈ alone (ker A) S P) :=
  convolution_iff (fstU ne) (sndU ne) (liftU ne) _ _ _ w₀ x y

#print axioms interval_bound
#print axioms interval_iff
end FirstPrimes.PairGlue
