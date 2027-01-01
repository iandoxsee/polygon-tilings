import OrbitDescent
import TraceScreen

namespace Granville.SplitOrbit
variable {A B V : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup V]

/-- The two global subset choices in the kernel force the same global
branch at all places. Deep corrections have zero test. -/
theorem mask (test : B →+ V) (f : A →+ B)
    (global : ∀ a, test (f a) = 0) (halfD : B)
    (branches : Set B) (ker : ∀ x ∈ branches, test x = 0 → x = 0 ∨ x = halfD)
    (a : A) (z w : B) (hw : w ∈ branches) (hz : test z = 0)
    (half : f a = w + z) : w = 0 ∨ w = halfD := by
  apply ker w hw
  have eq := global a
  rwa [half, map_add, hz, add_zero] at eq

/-- Local halves need not be unique. Only local 2-torsion that survives
the linear test must be trivial. -/
theorem allDepths (f : A →+ B) (test : B →+ V)
    (global : ∀ a, test (f a) = 0)
    (formal : AddSubgroup B) (localZero : ∀ x ∈ formal, test x = 0)
    (detect : ∀ x : B, x+x = 0 → test x = 0 → x = 0)
    (divide : ∀ a, f a ∈ formal → ∃ c, c+c = a)
    (z : B) (hz : z ∈ formal)
    (stop : ∀ x : B, x+x ≠ z) (n : ℕ) :
    ∀ a, f a ≠ (2^n : ℕ) • z := by
  induction n with
  | zero =>
    intro a ha
    rw [pow_zero, one_smul] at ha
    obtain ⟨c,hc⟩ := divide a (ha.symm ▸ hz)
    exact stop (f c) (by rw [←map_add,hc,ha])
  | succ n ih =>
    intro a ha
    have mem := formal.nsmul_mem hz (2^(n+1))
    obtain ⟨c,hc⟩ := divide a (ha.symm ▸ mem)
    apply ih c
    apply sub_eq_zero.mp
    apply detect
    · rw [sub_add_sub_comm, ←map_add, hc, ha, pow_succ', mul_smul, two_smul, sub_self]
    · rw [map_sub, global, localZero _ (formal.nsmul_mem hz _), sub_zero]

open Granville.TraceScreen
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem threeScreens :
    passed 127 11 37 12 104 103 53 = true ∧
    passed 241 21 40 2 23 235 121 = true ∧
    passed 641 27 107 106 95 6 127 = true := by
  decide +kernel

#print axioms threeScreens
#print axioms mask
#print axioms allDepths
end Granville.SplitOrbit
