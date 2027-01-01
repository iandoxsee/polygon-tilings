import BothCases
namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m l q p w : ℕ} {s : List ℕ}

/-- Both tests apply to the whole ray. The earlier rank is at r, not q. -/
theorem bothPowers {b k : ℕ} (hp : Admissible P Q) (bp : 0<b)
    (supp : ∀ j, Nat.Prime j → j ∣ b → j ∣ m)
    (qr : Nat.Prime q) (gt : 1<m) (hn : 12<m*q) (sf : Squarefree (m*q))
    (shift : q=1+2*k*m)
    (pr : Nat.Prime l) (odd : 2<l) (big : l+1<q)
    (cov : Covered (m*q) q l) (nonsq : ¬∃ z : ZMod l, (oriented q:ZMod l) = z^2)
    (rp : Nat.Prime r) (law : ∀ j, (r:ℤ) ∣ U P Q j ↔ b*m ∣ j)
    (nr : ¬∃ z : ZMod r, (q:ZMod r) = z^2)
    (a : ℕ) : HasWitness P Q (b*m*q^(a+1)) := by
  let t := b*q^a
  have tp : 0<t := Nat.mul_pos bp (pow_pos qr.pos _)
  have cop := (Nat.squarefree_mul_iff.mp sf).1.pow_right a
  have red (j : ℕ) : (r:ℤ) ∣ U P Q (t*j) ↔ m ∣ j := by
    rw [law,show t*j=b*(q^a*j) by unfold t; ring,mul_dvd_mul_iff_left bp.ne']
    exact ⟨cop.dvd_of_dvd_mul_left, fun d => dvd_mul_of_dvd_right d _⟩
  have unit : ¬(r:ℤ) ∣ U P Q t := by
    simpa [Nat.dvd_one,show m ≠ 1 by omega] using (red 1).not
  have rp' : LayerPrimitive.Prime r := Nat.prime_def.mp rp
  obtain ⟨ap,mul,_⟩ := powerPair hp tp
  have rl (j : ℕ) : (r:ℤ) ∣ U (V P Q t) (Q^t) j ↔ m ∣ j := by
    rw [←red,mul]
    exact ⟨fun d => dvd_mul_of_dvd_right d _,fun d => (rp'.zsplit d).resolve_left unit⟩
  have st : ∀ r, Nat.Prime r → r ∣ t → r ∣ m*q := by
    intro r rp d
    rcases rp.dvd_mul.mp d with y|y
    · exact dvd_mul_of_dvd_left (supp r rp y) _
    · exact dvd_mul_of_dvd_right (rp.dvd_of_dvd_pow y) _
  rw [show b*m*q^(a+1)=t*(m*q) by unfold t; rw [pow_succ];ring,
    powerOdd hp tp (by omega) st]
  exact bothCases ap hn sf qr gt shift pr odd big cov nonsq rp rl nr

#print axioms bothPowers
end Granville
