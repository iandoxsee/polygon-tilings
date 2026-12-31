import CyclicReduction
import LatticeRoots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Package the finite reduction for a cyclotomic order. No component
decomposition or trace formula is stipulated as a hypothesis.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.CyclicPackage
open Polynomial LatticeDigit LatticeRows CyclicCoordinates BinaryCyclotomic CyclicReduction
noncomputable section

abbrev K := AlgebraicClosure (ZMod 2)

variable {A : Type} [CommRing A] {M e b : ℕ}

/-- Lift one component by a CRT exponent, retaining the full
order in characteristic zero. The reduced order may be smaller. -/
theorem part {D : Type} [CommRing D] {g : A} {s t : D} {m n : ℕ}
    (π : A →+* D) (ρ : A →+* A) (inv : ρ g*g=1)
    (prim : IsPrimitiveRoot g (m*n)) (red : π g = s*t)
    (hs : s^m = 1) (ht : t^n = 1) (cp : m.Coprime n)
    (hm : 0 < m) (hn : 1 < n) :
    ∃ x : A, IsPrimitiveRoot x n ∧ ρ x*x=1 ∧ π x = t := by
  letI : NeZero n := ⟨by omega⟩
  letI : Fact (1<n) := ⟨hn⟩
  let r := ((m : ZMod n)⁻¹).val
  have mu := (ZMod.isUnit_iff_coprime m n).mpr cp
  have rc : r.Coprime n := by
    apply (ZMod.isUnit_iff_coprime r n).mp
    unfold r
    rw [ZMod.natCast_zmod_val]
    exact isUnit_of_mul_isUnit_right (x:=(m : ZMod n))
      (by rw [ZMod.mul_inv_of_unit _ mu]; exact isUnit_one)
  have mod : (m*r)%n = 1 := by
    rw [← ZMod.val_natCast,Nat.cast_mul]
    unfold r
    rw [ZMod.natCast_zmod_val,ZMod.mul_inv_of_unit _ mu,ZMod.val_one]
  have eq := Nat.mod_add_div (m*r) n
  rw [mod] at eq
  have gp : IsPrimitiveRoot (g^m) n := prim.pow (Nat.mul_pos hm (by omega)) rfl
  refine ⟨(g^m)^r,gp.pow_of_coprime r rc,LatticeRoots.inverse_pow
    (LatticeRoots.inverse_pow inv _) _,?_⟩
  rw [← pow_mul,map_pow,red,mul_pow,pow_mul s,hs,one_pow,one_mul,
    ← eq,pow_add,pow_one,pow_mul,ht,one_pow,mul_one]

variable [NeZero e] [NeZero M]

theorem setup (p : PowerBasis ℤ A) (ρ : A →+* A) (inv : ρ p.gen*p.gen=1)
    (poly : minpoly ℤ p.gen = cyclotomic (2*e*M) ℤ)
    (prim : IsPrimitiveRoot p.gen (2*e*M)) (om : Odd M) (hm : 1<M)
    (pe : e=2^b) (he : 4 ∣ e) :
    ∃ (C : Coordinates (Base M) (R M e)) (U : C.Lift A) (β : R M e →+* R M e)
        (s t : A) (G : Chart C K M e (U.π t)),
      Finite (R M e) ∧ (∃ z : K, IsPrimitiveRoot z M) ∧
      IsPrimitiveRoot s (2*e) ∧ IsPrimitiveRoot t M ∧ ρ s*s=1 ∧ ρ t*t=1 ∧
      U.π s = C.S ∧ (∀ x, U.π (ρ x) = β (U.π x)) ∧
      (∀ u ∈ primitiveRoots M K, ∀ x y, G.coeff u x = 0 → G.coeff u (x*y) = 0) ∧
      (∀ x, C.L (β x) = C.L x) ∧
      (∀ x, β (C.D.d x) = C.D.d (β x)) ∧ β (C.S^C.b) = C.S^C.b := by
  haveI : NeZero (M : K) := ⟨LargeTwo.card_ne K om⟩
  obtain ⟨z,root⟩ := IsAlgClosed.exists_root (cyclotomic M K) (by
    intro h
    rw [degree_eq_natDegree (cyclotomic.monic M K).ne_zero,natDegree_cyclotomic] at h
    exact (Nat.totient_pos.mpr om.pos).ne' (by exact_mod_cast h))
  have hz : IsPrimitiveRoot z M := isRoot_cyclotomic_iff.mp root
  have div : 2 ∣ e := dvd_trans (by decide : 2 ∣ 4) he
  have cp : (2*e).Coprime M := by
    rw [pe,← pow_succ']; exact (Nat.coprime_two_left.mpr om).pow_left _
  have sp : S (Base M) e ^ (2*e) = 1 := by rw [pow_mul',S_pow,one_pow]
  have high : 1 < 2*e := by have := NeZero.ne e; omega
  let C := coordinates (traceData hz om hm) div
  let L := CyclicReduction.lift p hz om hm pe div poly
  have h : L.π p.gen = S (Base M) e * U M e := reduce_gen p hz om pe poly
  obtain ⟨t,pt,it,rt⟩ := part L.π ρ inv prim h sp (U_pow hz) cp (by omega) hm
  have pr : IsPrimitiveRoot p.gen (M*(2*e)) := by rwa [mul_comm]
  obtain ⟨s,ps,is',rs⟩ := part L.π ρ inv pr (h.trans (mul_comm _ _))
    (U_pow hz) sp cp.symm (by omega) high
  have cg : ∃ G : Chart C K M e (L.π t),
      ∀ u ∈ primitiveRoots M K, ∀ x y, G.coeff u x = 0 → G.coeff u (x*y) = 0 := by
    rw [rt]
    exact ⟨chart (splitting hz om hm) div,stable (splitting hz om hm) div⟩
  obtain ⟨G,st⟩ := cg
  exact ⟨C,L,bar e (BinaryCyclotomic.conj hz),s,t,G,finite_of_base C,⟨z,hz⟩,
    ps,pt,is',it,rs,reduction_conj p hz om pe poly ρ inv,st,
    bar_trace (B:=traceData hz om hm) div _ (trace_conj hz om),
    bar_deriv div _,bar_half div _⟩

#print axioms part
#print axioms setup
end
end FirstPrimes.CyclicPackage
