import LiftTheorem

namespace FirstPrimes.RoughLift

/-- d = 11, g = 1, C = 2, R = 17. Both starting entries are
multiples of 17. The first small slope is 4. -/
theorem sharedExample :
    17 ∣ 344114 ∧ 17 ∣ 192321 ∧
    Walk 34 19 10121 192321 2 1 19890 9571 ∧
    19890 = 2*9571 + 748 ∧ 9571+1496 ≡ 9571 [MOD 2*748] := by
  refine ⟨by decide,by decide,?_,by decide,by decide⟩
  have h : Walk 34 19 10121 192321 34 19 344114 192321 := .start
  have h₁ : Walk 34 19 10121 192321 19 4 192321 40528 :=
    .step (k:=1) h (by decide) (by decide) (by decide) (by decide)
  have h₂ : Walk 34 19 10121 192321 4 3 40528 30209 :=
    .step (k:=2) h₁ (by decide) (by decide) (by decide) (by decide)
  have h₃ : Walk 34 19 10121 192321 3 2 30209 19890 :=
    .step (k:=1) h₂ (by decide) (by decide) (by decide) (by decide)
  exact .step (k:=1) h₃ (by decide) (by decide) (by decide) (by decide)

/-- Universal over M, all positive positions through 9, both orientations
and every positive path state, without assuming a comparison law. -/
theorem sharedExampleSafe (M : ℕ) : Safe 11 M 9 34 19 10121 192321 := by
  have ch : Choice 1 11 2 1 :=
    ⟨rfl,.inl ⟨rfl,rfl⟩,⟨1,rfl⟩,by decide,by decide,by decide⟩
  intro v s a b path
  have ok (y : ℕ) (p : 0<y) (l : y≤9) :=
    noFoldTie 1 11 2 1 17 11 10121 19 192321 v s a b M y
      ⟨0,rfl⟩ (by decide) (by decide) rfl ch (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) path p (by omega) (by dsimp;omega)
  exact ⟨fun y p l k r => (ok y p l k r).1,fun y p l k r => (ok y p l k r).2⟩

#print axioms sharedExample
#print axioms sharedExampleSafe
end FirstPrimes.RoughLift
