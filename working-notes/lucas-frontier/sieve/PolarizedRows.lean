import Mathlib.NumberTheory.ArithmeticFunction

/-! Binary polarization of a residue row acting on classes.
Ian Doxsee used Astra 6.3 extensively. The arithmetic hypotheses are inputs. -/
namespace FirstPrimes.PolarizedRows

variable {U C : Type*} [AddCommGroup U] [AddCommGroup C]
variable (b : U →+ (C →+ C)) (x : U →+ C)

/-- The row of each input kills its own class. In characteristic two the
two cross terms therefore coincide. -/
theorem cross (two : ∀ a : C, a + a = 0) (self : ∀ u, b u (x u) = 0)
    (u v : U) : b u (x v) = b v (x u) := by
  have h := self (u + v)
  rw [map_add, map_add, AddMonoidHom.add_apply, map_add, map_add,
    self, self, zero_add, add_zero] at h
  exact add_right_cancel (h.trans (two _).symm)

/-- Conjugation by one lift acts on classes by g and on rows by the
inverse rotation. The image of x must exhaust the class space. -/
theorem fixedTwice (two : ∀ a : C, a + a = 0) (self : ∀ u, b u (x u) = 0)
    (onto : Function.Surjective x)
    (g : C →+ C) (T : U → U)
    (cl : ∀ u, x (T u) = g (x u))
    (row : ∀ u w, g (b (T u) w) = b u w)
    (comm : ∀ u w, b u (g w) = g (b u w))
    (u : U) (w : C) : g (g (b u w)) = b u w := by
  obtain ⟨v,rfl⟩ := onto w
  rw [cross b x two self u v, ← comm, ← cl, cross b x two self v (T u), row]
  exact cross b x two self u v

/-- An action with no nonzero fixed class has no two-cycle in a
binary vector space. Thus each individual row kills every class. -/
theorem annihilates (two : ∀ a : C, a + a = 0) (self : ∀ u, b u (x u) = 0)
    (onto : Function.Surjective x)
    (g : C →+ C) (T : U → U)
    (cl : ∀ u, x (T u) = g (x u))
    (row : ∀ u w, g (b (T u) w) = b u w)
    (comm : ∀ u w, b u (g w) = g (b u w))
    (free : ∀ w, g w = w → w = 0)
    (u : U) (w : C) : b u w = 0 := by
  have h := fixedTwice b x two self onto g T cl row comm u w
  apply free
  have hz : g (b u w) + b u w = 0 := by
    apply free
    rw [map_add, h, add_comm]
  exact add_right_cancel (hz.trans (two _).symm)

#print axioms cross
#print axioms fixedTwice
#print axioms annihilates

end FirstPrimes.PolarizedRows
