import FirstPrimes.ExceptionalScale

namespace FirstPrimes.ExceptionalEnd
open FirstPrimes.ResidueMoves FirstPrimes.FloorBoundary FirstPrimes.UnitOrbit
open FirstPrimes.TransferBits FirstPrimes.VanishingBridge FirstPrimes.ExceptionalOrbit
open FirstPrimes.Adjacent FirstPrimes.ThreeCharacter FirstPrimes.ExceptionalScale
open FirstPrimes.FourTerm FirstPrimes.AuxiliaryThree

variable {k d q : ℕ} {ps : List ℕ} [Fact q.Prime]

theorem eliminate (l : Level k ps) (up : Level (3*k) (3::ps)) (no : ¬ 3 ∣ k)
    (full : Full k ps) (eq : k = d*q) (co : d.Coprime q) (big : 1 < d) (hq : 7 ≤ q)
    (sign : Twist k d q) : False := by
  choose f hf df ef using witness no eq co
  have h (x : ZMod q) : f x % 3 ≠ 0 := by rw [hf];decide
  apply impossible hq (fun x => addThree k ps (f x) 3)
  · intro a x ha hx
    apply ratio l up no full sign eq (f x) (f (a*x)) (h _) (h _) (df _) (df _) (by rwa [ef]) a ha
    rw [ef,ef]
  intro x hx hu hv
  let y := f x
  have ey : (y:ZMod q) = x := ef x
  have hy : y%3 = 2 := hf x
  have dy : (d:ℤ) ∣ y := df x
  have u : (y+1)%3 = 0 := by omega
  have v : (y-2)%3 = 0 := by omega
  have eu : (↑(y+1):ZMod q) ≠ 0 := by push_cast; rwa [ey]
  have ev : (↑(y-2):ZMod q) ≠ 0 := by push_cast; rwa [ey]
  have two : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr
    (by obtain ⟨m,hm⟩ := l.odd;omega)
  have dk : d ∣ k := by rw [eq];exact dvd_mul_right _ _
  have prime : q.Prime := Fact.out
  have y0 : y ≡ 0 [ZMOD (d:ℤ)] := by rw [Int.modEq_iff_dvd,zero_sub,dvd_neg];exact dy
  have cop {a : ℤ} (nz : (a:ZMod q) ≠ 0) (c : a.natAbs.Coprime d) :
      a.natAbs.Coprime k := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd] at nz
    rw [eq,Nat.coprime_mul_iff_right]
    exact ⟨c,(prime.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr nz)).symm⟩
  have cu := cop eu (by
    rw [Nat.coprime_iff_gcd_eq_one,gcd_eq (y0.add (Int.ModEq.refl 1))];simp)
  have cv := cop ev (by
    rw [Nat.coprime_iff_gcd_eq_one,gcd_eq (y0.sub (Int.ModEq.refl 2))]
    exact two.coprime_dvd_right dk)
  have unit := on_unit l up no full sign dk big
  have law : Laws (addThree k ps) := laws up
  have e := two_equations _ y (law.four _ _) (law.four _ _) law.swap law.neg
    (unit 1 _ (by decide) u cu (by simp)) (unit 2 _ (by decide) u cu two)
    (unit 2 _ (by decide) v cv two)
  have h3 : (3:ZMod q) ≠ 0 := by
    simpa using (mt (ZMod.natCast_eq_zero_iff 3 q).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have h2 : (2:ZMod q) ≠ 0 := by
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 q).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have h6 : (6:ZMod q) ≠ 0 := by rw [show (6:ZMod q)=3*2 by ring];exact mul_ne_zero h3 h2
  have eval := residue l up no full sign eq
  rw [eval y _ (h x) u cu dy eu _ (h (3*x/(x+1))) (df _)
        (by rw [ef];exact div_ne_zero (mul_ne_zero h3 hx) hu) (by rw [ef];push_cast;rw [ey]),
      eval (2*y) _ (by omega) v cv (dvd_mul_of_dvd_right dy _) ev _ (h (6*x/(x-2))) (df _)
        (by rw [ef];exact div_ne_zero (mul_ne_zero h6 hx) hv) (by rw [ef];push_cast;rw [ey];ring),
      eval y _ (h x) v cv dy ev _ (h (3*x/(x-2))) (df _)
        (by rw [ef];exact div_ne_zero (mul_ne_zero h3 hx) hv) (by rw [ef];push_cast;rw [ey])] at e
  exact e

theorem adjoined (l : Level k ps) (up : Level (3*k) (3::ps)) (no : ¬ 3 ∣ k)
    (full : Full k ps) (cover : Covers (3*k) (3::ps))
    (eq : k = d*q) (co : d.Coprime q) (big : 1 < d) (hq : 7 ≤ q)
    (sign : Invariant k ∨ Twist k d q) (x y : ℤ) : addThree k ps x y = 0 := by
  rcases sign with inv|exception
  · exact UnitOrbit.adjoined l up no cover full inv x y
  · exact (eliminate l up no full eq co big hq exception).elim

end FirstPrimes.ExceptionalEnd
