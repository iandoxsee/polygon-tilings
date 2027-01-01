import BothPowers
namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m l q p w : ℕ} {s : List ℕ}

/-- At 5 any prime factor of m above 3 supplies both congruences.
    No parity or discriminant sign restrictions on P,Q. -/
theorem fivePowers {b k : ℕ} (hp : Admissible P Q) (bp : 0<b)
    (supp : ∀ j, Nat.Prime j → j ∣ b → j ∣ m)
    (sf : Squarefree m) (pp : Nat.Prime p) (pm : p ∣ m) (p5 : 5 ≤ p)
    (qr : Nat.Prime q) (shift : q=1+2*k*m) (five : q%5=2 ∨ q%5=3)
    (rp : Nat.Prime r) (law : ∀ j, (r:ℤ) ∣ U P Q j ↔ b*m ∣ j)
    (nr : ¬∃ z : ZMod r, (q:ZMod r) = z^2)
    (a : ℕ) : HasWitness P Q (b*m*q^(a+1)) := by
  have mp : 0<m := Nat.pos_of_ne_zero sf.ne_zero
  have le := Nat.le_of_dvd mp pm
  have kp : 0<k := by
    by_contra! e
    rw [show k=0 by omega] at shift
    have := qr.two_le
    simp at shift; omega
  have high : 2*m<q := by nlinarith
  have both : Squarefree (m*q) := Nat.squarefree_mul_iff.mpr
    ⟨(qr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt mp (by omega))).symm,
      sf,qr.squarefree⟩
  have cov : Covered (m*q) q 5 := by
    obtain ⟨odd,th,_⟩ := largePrime pp p5
    have u : p%6 = 1 ∨ p%6 = 5 := by
      have f := Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)
      have g := Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)
      have : p%6 < 6 := Nat.mod_lt _ (by decide)
      interval_cases p%6 <;> omega
    exact ⟨⟨p,pp,dvd_mul_of_dvd_left pm _,by omega,odd,by omega⟩,
      ⟨p,pp,dvd_mul_of_dvd_left pm _,by omega,odd,by omega⟩⟩
  have no : ¬∃ z : ZMod 5, (oriented q:ZMod 5) = z^2 := by
    have t : ∀ x y : ZMod 5, x.val=2 ∨ x.val=3 → x ≠ y^2 ∧ -x ≠ y^2 := by decide
    rintro ⟨z,e⟩
    have f := t q z (by rw [ZMod.val_natCast];exact five)
    unfold oriented at e
    split at e
    · rw [Int.cast_natCast] at e;exact f.1 e
    · rw [Int.cast_neg,Int.cast_natCast] at e;exact f.2 e
  exact bothPowers hp bp supp qr (by omega) (by nlinarith) both shift
    (by decide : Nat.Prime 5) (by decide) (by omega) cov no rp law nr a

#print axioms fivePowers
end Granville
