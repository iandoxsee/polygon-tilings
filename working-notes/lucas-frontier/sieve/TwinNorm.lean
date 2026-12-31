import FirstPrimes.Primitive.SplitLucas
import Mathlib.Data.ZMod.Basic

/-! Two coprime nonsquare factors force a witness, without a hypothesis
on the sign of the discriminant. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.TwinNorm
open Lucas CycloOrder CyclotomicValuation TargetEquivalence SplitLucas
variable {P Q : ℤ} {n a b : ℕ}

private theorem extract (na : ¬ IsSquare a) (nb : ¬ IsSquare b)
    (cop : Nat.Coprime a b) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬ p ∣ b ∧ Odd ((a*b).factorization p) := by
  obtain ⟨p,pr,o⟩ := (LucasTarget.non_square a).mp na
  have pa : p ∣ a := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at o
    exact (by decide : ¬Odd 0) o
  have pb : ¬p ∣ b := fun h => pr.not_dvd_one (cop ▸ Nat.dvd_gcd pa h)
  have an : a ≠ 0 := fun h => na (by rw [h]; exact ⟨0,rfl⟩)
  have bn : b ≠ 0 := fun h => nb (by rw [h]; exact ⟨0,rfl⟩)
  refine ⟨p,pr,pa,pb,?_⟩
  rw [Nat.factorization_mul an bn,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd pb,add_zero]
  exact o

theorem two_factors (co : P.gcd Q = 1) (hn : 1<n)
    (nz : ∀ j, 0<j → W P Q j ≠ 0)
    (split : (signedPart P (-Q) n).natAbs = a*b)
    (odd : ¬2 ∣ a*b) (cop : Nat.Coprime a b)
    (na : ¬ IsSquare a) (nb : ¬ IsSquare b) : Witness P Q n := by
  have cp := (Int.isCoprime_iff_gcd_eq_one.mpr co).neg_right
  have non : ∀ j, 0<j → U P (-Q) j ≠ 0 := by
    intro j hj
    rw [← minus]
    exact nz j hj
  have f : Factors P (-Q) (signedPart P (-Q)) := signed_factors cp non
  have un := non n (by omega)
  have ok (p : ℕ) (hp : p.Prime) (hit : p ∣ a*b) (o : Odd ((a*b).factorization p))
      (away : ¬ p ∣ n) : Witness P Q n := by
    haveI : Fact p.Prime := ⟨hp⟩
    rw [← split] at hit o
    have h := Int.natCast_dvd.mpr hit
    obtain ⟨d,r⟩ := primitive f hn un cp h away
    refine ⟨p,hp,?_,?_,?_⟩
    · rw [← Int.natCast_dvd, sub_eq_add_neg, ← mul_neg]; exact d
    · intro j
      rw [minus, ← Int.natCast_dvd]
      exact r j
    · rw [minus,multiplicity f hn un cp h away]
      exact o
  obtain ⟨p,hp,pa,pb,op⟩ := extract na nb cop
  obtain ⟨q,hq,qb,_,oq⟩ := extract nb na cop.symm
  rw [mul_comm b a] at oq
  have pa' : p ∣ a*b := dvd_mul_of_dvd_left pa _
  have qb' : q ∣ a*b := dvd_mul_of_dvd_right qb _
  by_cases pn : p ∣ n
  · apply ok q hq qb' oq
    intro qn
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : Fact q.Prime := ⟨hq⟩
    have po := hp.eq_two_or_odd.resolve_left (fun h => odd (h ▸ pa'))
    have qo := hq.eq_two_or_odd.resolve_left (fun h => odd (h ▸ qb'))
    rw [← split] at pa' qb'
    have eq := le_antisymm (largest f hn un cp (Int.natCast_dvd.mpr qb') qo hp po pn)
      (largest f hn un cp (Int.natCast_dvd.mpr pa') po hq qo qn)
    exact pb (eq ▸ qb)
  · exact ok p hp pa' op pn

private theorem residue (x : ZMod 8) : x*x ≠ 3 ∧ x*x ≠ 5 := by
  revert x
  decide +kernel

private theorem not_square {x : ℕ} (h : (x : ZMod 8) = 3 ∨ (x : ZMod 8) = 5) :
    ¬ IsSquare x := by
  rintro ⟨y,rfl⟩
  rw [Nat.cast_mul] at h
  exact h.elim (residue y).1 (residue y).2

/-- It suffices to know the residues of the two absolute norms.
No comparison of their real signs is needed. -/
theorem two_residues (co : P.gcd Q = 1) (hn : 1<n)
    (nz : ∀ j, 0<j → W P Q j ≠ 0)
    (split : (signedPart P (-Q) n).natAbs = a*b) (cop : Nat.Coprime a b)
    (ha : (a : ZMod 8) = 3 ∨ (a : ZMod 8) = 5)
    (hb : (b : ZMod 8) = 3 ∨ (b : ZMod 8) = 5) : Witness P Q n := by
  apply two_factors co hn nz split _ cop (not_square ha) (not_square hb)
  intro h
  obtain ⟨c,hc⟩ := h
  have eq := congrArg (fun z : ℕ => (z : ZMod 8)) hc
  simp only [Nat.cast_mul, Nat.cast_ofNat] at eq
  have parity : ∀ x y z : ZMod 8, (x=3 ∨ x=5) → (y=3 ∨ y=5) → x*y ≠ 2*z := by
    decide +kernel
  exact parity a b c ha hb eq

#print axioms two_factors
#print axioms two_residues
end FirstPrimes.TwinNorm
