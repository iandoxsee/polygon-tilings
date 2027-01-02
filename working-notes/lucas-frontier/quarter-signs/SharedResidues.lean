import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Granville.SharedResidues

/-- Push the vanishing of a norm from an intermediate field back upstairs.
The field norm and restriction are represented by their maps on classes. -/
theorem inertia_norm {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (down : A →+ B) (up : B →+ A) (x : A) (g : A →+ A) (n : ℕ)
    (norm : up (down x) = ∑ i ∈ Finset.range n, g^[i] x)
    (vanish : down x = 0) : ∑ i ∈ Finset.range n, g^[i] x = 0 := by
  rw [← norm, vanish, map_zero]

/-- A zero norm for a tame inertia involution forces invariance. -/
theorem involution {A : Type*} [AddCommGroup A] (x y : A)
    (zero : x + y = 0) (binary : x + x = 0) : y = x :=
  add_left_cancel (zero.trans binary.symm)

/-- Squaring the difference operator doubles the stride. -/
theorem double_stride {A : Type*} [AddCommGroup A] (g : A →+ A)
    (two : ∀ a : A, a + a = 0) (x : A) :
    (x + g x) + g (x + g x) = x + g (g x) := by
  rw [map_add, ← add_assoc, add_assoc x, two, add_zero]

/-- Two local observations have to match the very same fixed class.
The local alternatives may be nonlinear sets. -/
theorem paired {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (F : AddSubgroup A) (r : A →+ B) (s : A →+ C)
    (U : Set B) (V : Set C) (y : A) (hy : y ∈ F)
    (left : r y ∈ U) (right : s y ∈ V)
    (disjoint : ∀ z ∈ F, z ≠ 0 → r z ∈ U → s z ∉ V) : y = 0 := by
  by_contra h
  exact disjoint y hy h left right

/-- Simultaneous separation at all depths. For a commuting 2-group one
can use a list of generators. The hypotheses here are the resulting
fixed-space test and the local restrictions on each successive difference. -/
theorem synchronized {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (two : ∀ a : A, a + a = 0) (f : A →+ A)
    (r : A →+ B) (s : A →+ C) (U : Set B) (V : Set C)
    (d : ℕ → A) (step : ∀ j, d (j+1) = d j + f (d j))
    (L : ∀ j, r (d j) ∈ U) (R : ∀ j, s (d j) ∈ V)
    (separate : ∀ y, f y = y → y ≠ 0 → r y ∈ U → s y ∉ V)
    (m : ℕ) (last : d m = 0) : d 0 = 0 := by
  induction m with
  | zero => exact last
  | succ m ih =>
    apply ih
    rw [step] at last
    by_contra nz
    exact separate _ (involution _ _ last (two _)) nz (L m) (R m)

/-- For order four the norm relation stops the difference chain at three. -/
theorem third {A : Type*} [AddCommGroup A] (f : A →+ A)
    (two : ∀ a : A, a + a = 0) (x : A)
    (norm : x + f x + f (f x) + f (f (f x)) = 0) :
    f (x + f (f x)) = x + f (f x) := by
  apply involution _ _ _ (two _)
  rw [map_add, ← add_assoc, add_right_comm x (f (f x))]
  exact norm

/-- A new prime acts by two substitutions, which cancel on equal inputs. -/
theorem attach {X A : Type*} [AddCommGroup A] (F : X → A)
    (c : X → X) (g : A →+ A) (x : X) (fixed : c x = x)
    (trivial : g (F x) = F x) (two : ∀ y : A, y + y = 0) :
    F (c x) + g (F x) = 0 := by rw [fixed, trivial, two]

/-- Once an entire local map vanishes it stays zero under every attachment. -/
theorem propagate {X A : Type*} [AddCommGroup A] (F : ℕ → X → A)
    (c : ℕ → X → X) (g : ℕ → A →+ A)
    (step : ∀ i x, F (i+1) x = F i (c i x) + g i (F i x))
    (start : ∀ x, F 0 x = 0) (i : ℕ) : ∀ x, F i x = 0 := by
  induction i with
  | zero => exact start
  | succ i ih => intro x; rw [step, ih, ih, map_zero, zero_add]

/-- Detect the starting class from two incompatible required values of
its second difference. Both restrictions can allow a nonzero value. -/
theorem conflict {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (two : ∀ a : A, a + a = 0) (f : A →+ A) (r : A →+ B) (s : A →+ C)
    (x a b : A) (diff : A →+ A) (hd : ∀ y, diff y = y + f y)
    (comm : ∀ y, r y = 0 → r (diff y) = 0)
    (fixed : f (diff (diff x)) = diff (diff x))
    (detect : ∀ y, f y = y → r y = 0 → y = 0)
    (atR : r x = 0 ∨ diff (diff x) = a)
    (atS : s x = 0 ∨ diff (diff x) = b)
    (nonzero : r x ≠ 0 → diff (diff x) ≠ 0)
    (commS : ∀ y, s y = 0 → s (diff y) = 0)
    (detectS : ∀ y, f y = y → s y = 0 → y = 0)
    (ne : a ≠ b) : x = 0 := by
  have clear : r x = 0 := by
    by_contra h
    rcases atS with hs|hs
    · exact nonzero h (detectS _ fixed (commS _ (commS _ hs)))
    · exact ne ((atR.resolve_left h).symm.trans hs)
  have twice := detect _ fixed (comm _ (comm _ clear))
  rw [hd (diff x)] at twice
  have once := detect _ (involution _ _ twice (two _)) (comm _ clear)
  rw [hd] at once
  exact detect _ (involution _ _ once (two _)) clear


/-- Every nonempty chain of attachments takes values in the same subgroup
of pair differences. There is no upper bound on the number of steps. -/
theorem span_chain {X A : Type*} [AddCommGroup A]
    (F : ℕ → X → A) (c : ℕ → X → X) (D : Set X) (W : AddSubgroup A)
    (stable : ∀ i x, x ∈ D → c i x ∈ D)
    (pairs : ∀ x ∈ D, ∀ y ∈ D, F 0 x + F 0 y ∈ W)
    (recurrence : ∀ i x, F (i+1) x = F i (c i x) + F i x)
    (i : ℕ) : ∀ x ∈ D, F (i+1) x ∈ W := by
  induction i with
  | zero =>
    intro x hx
    rw [recurrence]
    exact pairs _ (stable 0 x hx) _ hx
  | succ i ih =>
    intro x hx
    rw [recurrence]
    exact W.add_mem (ih _ (stable (i+1) x hx)) (ih _ hx)

/-- A local linear test on one old orbit suffices at *every* positive
depth when zero residues detect the admissible global classes. -/
theorem uniform {X A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (F : ℕ → X → A) (c : ℕ → X → X) (D : Set X) (W : AddSubgroup A)
    (stable : ∀ i x, x ∈ D → c i x ∈ D)
    (pairs : ∀ x ∈ D, ∀ y ∈ D, F 0 x + F 0 y ∈ W)
    (recurrence : ∀ i x, F (i+1) x = F i (c i x) + F i x)
    (r : B →+ A) (P : A →+ C) (Y : AddSubgroup B)
    (inj : ∀ a ∈ W, P a = 0 → a = 0)
    (restriction : ∀ y ∈ Y, P (r y) = 0)
    (detect : ∀ y ∈ Y, r y = 0 → y = 0)
    (i : ℕ) (x : X) (hx : x ∈ D) (y : B) (hy : y ∈ Y)
    (localValue : r y = F (i+1) x) : y = 0 := by
  apply detect y hy
  apply inj _ _ (restriction y hy)
  rw [localValue]
  exact span_chain F c D W stable pairs recurrence i x hx

end Granville.SharedResidues
open Granville.SharedResidues
#print axioms Granville.SharedResidues.inertia_norm
#print axioms Granville.SharedResidues.involution
#print axioms Granville.SharedResidues.double_stride
#print axioms Granville.SharedResidues.paired
#print axioms Granville.SharedResidues.synchronized
#print axioms Granville.SharedResidues.third
#print axioms Granville.SharedResidues.attach
#print axioms Granville.SharedResidues.propagate
#print axioms Granville.SharedResidues.conflict
#print axioms Granville.SharedResidues.span_chain
#print axioms Granville.SharedResidues.uniform
