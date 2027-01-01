import MovingMoment

namespace Granville
open LayerPrimitive LucasCube Finset

/-- A family member can vary both coefficients and all prime powers in
the multiplier. The multiplier is stride * base. -/
structure WindowProblem where
  P : ℤ
  Q : ℤ
  hp : Admissible P Q
  w : ℕ
  m : ℕ
  s : List ℕ
  hw : 0<w
  support : ∀ j, Nat.Prime j → j ∣ w → j ∣ m
  sf : Squarefree m
  en : m = 1*LucasCube.rad s
  cs : Complete m s
  nd : s.Nodup

def WindowProblem.value (a : WindowProblem) (b : Bool × Bool) (q : ℕ) :=
  optionValue b q * face a.P a.Q q a.w a.s

/-- A finite joint bound. The analytic estimates for the correlations
on the right are separate mathematical inputs. -/
theorem windowBound {ι : Type} (B : Finset ι) (a : ι → WindowProblem)
    (I E L : Finset ℕ) (x : ℕ → ℕ) (sub : E ⊆ I)
    (failure : ∀ k ∈ E, ∃ i ∈ B, Nat.Prime (x k) ∧ 13 ≤ x k ∧ (a i).m < x k ∧
      ¬HasWitness (a i).P (a i).Q ((a i).w * (a i).m * x k))
    (f : ι × (Bool × Bool) → ℕ → ℕ → ℝ)
    (localLaw : ∀ k ∈ E, ∀ i ∈ B, ∀ b, ∀ l ∈ L,
      residueSquare l ((a i).value b (x k)) → f (i,b) l k = 1) :
    (E.card:ℝ) * (L.card:ℝ)^2 ≤
      ∑ b ∈ B ×ˢ (univ : Finset (Bool × Bool)), ∑ l ∈ L, ∑ j ∈ L,
        ∑ k ∈ I, f b l k * f b j k := by
  apply simultaneousMoment _ I E L sub f
  intro k hk
  obtain ⟨i,hi,pr,q13,gt,fail⟩ := failure k hk
  obtain ⟨t,ht,y,eq⟩ := movingNecessary (a i).hp (a i).hw (a i).support
    (a i).sf pr q13 gt (a i).en (a i).cs (a i).nd fail
  obtain ⟨b,hb⟩ := optionsCover ht
  refine ⟨(i,b),mem_product.mpr ⟨hi,mem_univ _⟩,fun l hl =>
    localLaw k hk i hi b l hl ⟨y,?_⟩⟩
  rw [WindowProblem.value,hb,eq,Int.cast_pow]

#print axioms windowBound
end Granville
