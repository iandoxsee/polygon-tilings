import Mathlib.NumberTheory.ArithmeticFunction

/-! Removing simultaneous two-torsion shifts and iterating to depth one.
Arithmetic and the concrete linear test are inputs.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.AlignedDepth

variable {V T G B : Type*} [AddCommGroup T] [AddCommGroup G]
  [AddCommGroup B]

/-- A checked left inverse on the normalized columns suffices.
The common torsion code is allowed to be nonzero. -/
theorem constantCode (test : (V → T) →+ B) (v₀ : V)
    (ignore : ∀ t : T, test (fun _ => t) = 0)
    (inject : ∀ a : V → T, a v₀ = 0 → test a = 0 → a = 0)
    (a : V → T) (ok : test a = 0) : ∃ t, ∀ v, a v = t := by
  let b : V → T := fun _ => a v₀
  have h := inject (a-b) (by simp [b]) (by rw [map_sub, ok, ignore, sub_zero])
  exact ⟨a v₀, fun v => congrFun (sub_eq_zero.mp h) v⟩

/-- Deep n P records global point P, depth n+1, and a fixed nonzero
leading residue. The hypothesis at depth one is the trace obstruction. -/
theorem arbitraryDepth (test : (V → T) →+ B) (v₀ : V)
    (ignore : ∀ t : T, test (fun _ => t) = 0)
    (inject : ∀ a : V → T, a v₀ = 0 → test a = 0 → a = 0)
    (deep : ℕ → G → Prop) (torsion : T → G)
    (base : ∀ P, ¬ deep 0 P)
    (lift : ∀ n P, deep (n+1) P →
      ∃ H : G, ∃ a : V → T, test a = 0 ∧
        ∀ t, (∀ v, a v = t) → deep n (H - torsion t)) :
    ∀ n P, ¬ deep n P := by
  intro n
  induction n with
  | zero => exact base
  | succ n ih =>
    intro P hp
    obtain ⟨H,a,ok,adjust⟩ := lift n P hp
    obtain ⟨t,ht⟩ := constantCode test v₀ ignore inject a ok
    exact ih _ (adjust t ht)

#print axioms constantCode
#print axioms arbitraryDepth
end FirstPrimes.AlignedDepth
