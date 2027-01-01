import Std

/- Terminal sign contradiction from quartet-infinity.md.
The global descent and the rational-function identities are paper inputs. -/
namespace QuartetInfinity

/-- u corresponds to the index of the trace η_{4k} in the deep quartet.
    The two implications record the signs of the smallest Kummer root
    on the subintervals where we use them. -/
structure DeepRows (p : Nat) (f : Nat → Bool) : Prop where
  x : ∀ u, 0 < u → 4*u < p → u%2 = 0 → f u = true
  yLow : ∀ u, 0 < u → 6*u < p → u%2 = 1 → f (3*u) = f (2*u)
  yHigh : ∀ u, p < 3*u → 2*u < p → u%2 = 1 → f (3*u-p) ≠ f (p-2*u)

/-- The second and third indices differ by the two folding operations. -/
theorem collide (p m : Nat) (hp : p%2 = 1) (hm : m%4 = p%4)
    (lo : p < 18*m) (hi : 9*m < p)
    (f : Nat → Bool) (h : DeepRows p f) : False := by
  let u := (p-3*m)/2
  have left := h.yLow m (by omega) (by omega) (by omega)
  have right := h.yHigh u (by unfold u; omega) (by unfold u; omega) (by unfold u; omega)
  have ev := h.x (2*m) (by omega) (by omega) (by omega)
  have ev' := h.x (3*u-p) (by unfold u; omega) (by unfold u; omega) (by unfold u; omega)
  exact right (by rw [show p-2*u=3*m by unfold u; omega, left, ev, ev'])

theorem deep (p : Nat) (hp : p%2 = 1) (size : 63 < p)
    (f : Nat → Bool) (h : DeepRows p f) : False := by
  by_cases small : p ≤ 72
  · by_cases h3 : p%4 = 3
    · exact collide p 7 hp (by omega) (by omega) (by omega) f h
    · exact collide p 5 hp (by omega) (by omega) (by omega) f h
  · by_cases h3 : p%4 = 3
    · let m := 4*((p-28)/36)+3
      exact collide p m hp (by unfold m; omega) (by unfold m; omega)
        (by unfold m; omega) f h
    · let m := 4*((p-10)/36)+1
      exact collide p m hp (by unfold m; omega) (by unfold m; omega)
        (by unfold m; omega) f h

/-- An independent terminal contradiction for depth two.
    The three paired expressions and both extra ratios have
    zero sign by the order of their trace indices. -/
theorem shallow (p : Nat) (size : 20 < p) (a b c d e : Bool)
    (pos : ∀ u v : Nat, 0 < u → u < v → 2*v < p →
        ((u=1 ∧ v=5) → a=false) ∧
        ((u=2 ∧ v=10) → b=false) ∧
        ((u=3 ∧ v=9) → c=false))
    (extra : ∀ j i : Nat, 0 < j → j < i → 2*i < p →
      ((j=1 ∧ i=8) → d=false) ∧ ((j=2 ∧ i=4) → e=false))
    (row : a ^^ b ^^ c ^^ d ^^ e ^^ true = false) : False := by
  have h₁ := (pos 1 5 (by decide) (by decide) (by omega)).1 ⟨rfl,rfl⟩
  have h₂ := (pos 2 10 (by decide) (by decide) (by omega)).2.1 ⟨rfl,rfl⟩
  have h₃ := (pos 3 9 (by decide) (by decide) (by omega)).2.2 ⟨rfl,rfl⟩
  have h₄ := (extra 1 8 (by decide) (by decide) (by omega)).1 ⟨rfl,rfl⟩
  have h₅ := (extra 2 4 (by decide) (by decide) (by omega)).2 ⟨rfl,rfl⟩
  simp [h₁,h₂,h₃,h₄,h₅] at row

#print axioms deep
#print axioms shallow
end QuartetInfinity
