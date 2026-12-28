import FirstPrimes.LatticeBridge
import FirstPrimes.ExplicitComparison
open FirstPrimes FirstPrimes.Lucas FirstPrimes.LucasTarget
example (r : ExplicitComparison.Reciprocity) :
    ∀ P C : ℤ, 0 < P → IsCoprime P C → Odd P → Odd C → 0 < P^2 + 4*C →
    ∀ n : ℕ, 13 ≤ n → ∃ p : ℕ, p.Prime ∧ ¬p ∣ (P^2+4*C).natAbs ∧
      (∀ j : ℕ, p ∣ (U P C j).natAbs ↔ n ∣ j) ∧ Odd ((U P C n).natAbs.factorization p) := by
  intro P C hp co op oc hd n hn
  have a : Admissible P C := ⟨hp,co,op,oc,hd⟩
  obtain ⟨p,hp⟩ := ExplicitComparison.target r P C a n hn
  exact ⟨p,(rank_iff a (by omega : 0<n)).mp hp⟩

example (r : ExplicitComparison.Reciprocity) : TargetEquivalence.MinusTarget :=
  TargetEquivalence.equivalent.mp (ExplicitComparison.target r)

example (a : ℕ) (h : 13 ≤ 2^a) : Sampling.Good (2^a) := Sampling.powers a h
example (a : ℕ) (h : 13 ≤ 2^a*3) : Sampling.Good (2^a*3) := Sampling.triple a h
#print axioms FirstPrimes.ExplicitComparison.target
#check FirstPrimes.ExplicitComparison.target


-- Check the worked example on both sides of the remaining identity.
open FirstPrimes.SignAudit FirstPrimes.TraceUnits

set_option maxRecDepth 6000 in
example : jacobiSym (TraceUnits.eval (-3) 15 false 1 11) 61 =
    sign (interval 15 (1*11) + interval 15 1) := by
  letI : Fact (Nat.Prime 61) := ⟨by decide⟩
  rw [show TraceUnits.eval (-3) 15 false 1 11 = -89 by decide +kernel,
    show sign (interval 15 (1*11) + interval 15 1) = -1 by decide +kernel]
  apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
  rintro ⟨z,h⟩
  exact (by decide +kernel : ∀ y : ZMod 61, ((-89:ℤ):ZMod 61) ≠ y*y) z h

set_option maxRecDepth 6000 in
example : OddAt 1 1 61 15 := by
  have v : ∀ i ∈ Finset.Ico 1 15, ¬ (61:ℤ) ∣ U (1:ℤ) 1 i := by decide +kernel
  exact ⟨⟨by decide,by decide,by decide,fun i hi lt => v i (Finset.mem_Ico.mpr ⟨hi,lt⟩)⟩,
    0,by decide⟩

-- This route must reach exactly the same unrestricted conclusion.
example (l : LatticeBridge.LatticeInput) : LucasTarget.Target :=
  LatticeBridge.target l

example (l : LatticeBridge.LatticeInput) : TargetEquivalence.MinusTarget :=
  TargetEquivalence.equivalent.mp (LatticeBridge.target l)

#print axioms FirstPrimes.LatticeBridge.target
#check FirstPrimes.LatticeBridge.target
