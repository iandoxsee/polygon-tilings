import OrbitDescent

namespace Granville.OrbitDescent

/-- Compare Chevalley orders upstairs and downstairs (binary logarithms).
The order formulas, ramified-unit rank and class invariance are inputs. -/
theorem ambiguousDifference {a a₀ b b₀ u u₀ t t₀ : ℕ}
    (up : a + 1 + u = b + t) (down : a₀ + 1 + u₀ = b₀ + t₀)
    (small : b = b₀) (units : u + t₀ ≥ u₀ + t)
    (invariants : a₀ ≤ a) : a = a₀ := by
  omega

/-- On binary class groups an involution cannot have a nontrivial
module with zero invariants. -/
theorem binaryInvolution {A : Type} [AddCommGroup A] (s : A →+ A)
    (two : ∀ x : A, x + x = 0) (sq : ∀ x, s (s x) = x)
    (fix : ∀ x, s x = x → x = 0) (x : A) : x = 0 := by
  have h : x + s x = 0 := fix _ (by rw [map_add, sq, add_comm])
  exact fix _ (add_left_cancel (h.trans (two x).symm))

/-- Unknown real signs and allowed valuations need only be recovered
in the zero-digit fiber. X is the pair of global square classes,
S the signs and valuation bits, W the reciprocity and pairing checks. -/
theorem ambiguityDescent {X S D W : Type} [AddCommGroup X] [AddCommGroup S]
    [AddCommGroup D] [AddCommGroup W] (label : X →+ S) (digit : X →+ D)
    (test : S →+ W) (localCheck : D →+ W) (inj : Function.Injective test)
    (detect : ∀ x, digit x = 0 → label x = 0 → x = 0)
    (x : X) (compat : test (label x) = localCheck (digit x)) :
    localCheck (digit x) ∈ test.range ∧ (digit x = 0 → x = 0) := by
  refine ⟨⟨label x, compat⟩, fun h => detect x h (inj ?_)⟩
  rw [compat, h, map_zero, map_zero]

#print axioms ambiguousDifference
#print axioms binaryInvolution
#print axioms ambiguityDescent
end Granville.OrbitDescent
