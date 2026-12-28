import FirstPrimes.Sampling

/-! Assemble the unrestricted statement, isolating the missing arithmetic
implication. SignInput is a proposition, never an axiom. -/
namespace FirstPrimes.Assembly
open FirstPrimes.Lucas FirstPrimes.LucasTarget FirstPrimes.RankFactors
open FirstPrimes.AllSigns FirstPrimes.Sampling FirstPrimes.SignAudit

def SignInput : Prop :=
  ∀ P C : ℤ, Admissible P C → ∀ a m : ℕ, 3<m → Odd m →
    ∀ q : ℕ, ∀ [Fact q.Prime], Top m q →
    ∀ d b : ℕ, m = d*q^b → ¬q ∣ d →
    SquareClass q (part P C (2^a*m)) →
    ∃ e : ZMod 2, SignLaw m d q e ∧ (e=1 → ∃ y : ℕ, part P C (2^a*m) = q*y^2)

variable {P C : ℤ} {a m q : ℕ}

theorem failed (h : Admissible P C) (big : 3<m) (o : Odd m) (hp : q.Prime)
    (top : Top m q) (f : ¬∃ p, OddAt P C p (2^a*m)) : SquareClass q (part P C (2^a*m)) := by
  have bound := Nat.le_mul_of_pos_left m (by positivity : 0<2^a)
  have l := lower o hp top.1
  have odd := Nat.odd_iff.mp o
  have maxp : ∀ r : ℕ, r.Prime → r%2=1 → r ∣ 2^a*m → r≤q := by
    intro r pr ro dr
    apply top.2 _ pr
    apply (pr.dvd_mul.mp dr).resolve_left
    intro dv
    have := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow dv)
    omega
  have test := TargetFactors.outside_iff h (by omega : 1<2^a*m) (factors h)
    (dvd_mul_left m _) (by omega) big hp (hp.eq_two_or_odd.resolve_left (by omega))
    (dvd_mul_of_dvd_right top.1 _) maxp
  simp only [A,Int.natAbs_natCast] at test
  exact by_contradiction (fun n => f (test.mpr n))

theorem twenty (s : SignInput) : Good 20 := by
  intro P C h
  by_contra f
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have top : Top 5 5 := ⟨dvd_refl _,fun _ _ d => Nat.le_of_dvd (by decide) d⟩
  have sq := failed (a:=2) h (by decide) (by decide) (by decide) top f
  obtain ⟨e,law,t⟩ := s _ _ h 2 5 (by decide) (by decide) 5 top 1 1 (by decide) (by decide) sq
  obtain ⟨y,eq⟩ := t (five law)
  exact SmallFactors.no_five h y eq

theorem base (s : SignInput) (m : ℕ) (big : 5<m) (o : Odd m) (red : Reduced m ∨ m=25)
    (a : ℕ) : Good (2^a*m) := by
  intro P C h
  by_contra f
  rcases red with sf|rfl
  · obtain ⟨q,hp,top⟩ := largest (by omega : 1<m)
    haveI : Fact q.Prime := ⟨hp⟩
    have t := s _ _ h a m (by omega) o q top
    have sq := failed h (by omega) o hp top f
    have l := lower o hp top.1
    by_cases eq : q=3
    · subst q
      have eq := (Nat.ordProj_mul_ordCompl_eq_self m 3).symm.trans (mul_comm _ _)
      have nd := Nat.not_dvd_ordCompl hp (by omega : m ≠ 0)
      obtain ⟨e,law,_⟩ := t _ _ eq nd sq
      exact pure big o top eq nd e law
    obtain ⟨d,hd⟩ := top.1
    have nd : ¬ q ∣ d := fun dv => sf q hp eq (hd.symm ▸ mul_dvd_mul (dvd_refl _) dv)
    have md := hd.trans (mul_comm _ _)
    obtain ⟨e,law,_⟩ := t d 1 (by rw [pow_one];exact md) nd sq
    exact composite big o top md (by omega) sf e law
  · haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    have top : Top 25 5 := by
      refine ⟨by decide,fun p pr dv => ?_⟩
      exact ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp
        (pr.dvd_of_dvd_pow (show p ∣ 5^2 from dv))).le
    have sq := failed h (by decide) o (by decide) top f
    obtain ⟨e,law,_⟩ := s _ _ h a 25 (by decide) o 5 top 1 2 (by decide) (by decide) sq
    exact twentyfive e law

theorem target (s : SignInput) : Target := by
  intro P C h n hn
  obtain ⟨a,m,o,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  by_cases big : 5<m
  · exact strip (base s) m big o a P C h
  rw [Nat.odd_iff] at o
  rcases (show m=1 ∨ m=3 ∨ m=5 by omega) with rfl|rfl|rfl
  · rw [mul_one] at hn ⊢
    exact powers a hn _ _ h
  · exact triple a hn _ _ h
  · have l : 2≤a := by
      by_contra! b
      have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : a≤1)
      omega
    exact small 5 a 2 l (by decide) (by decide) (twenty s) _ _ h

end FirstPrimes.Assembly
