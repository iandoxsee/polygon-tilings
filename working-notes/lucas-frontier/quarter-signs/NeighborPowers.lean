import NeighborReturn
namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m l q p w : ℕ} {s : List ℕ}

/-- H=b*m is the rank, m its squarefree support. Check one cover to
    obtain the whole ray H*q^(a+1), allowing repetitions in H as well. -/
theorem neighborPowers {b : ℕ} (hp : Admissible P Q) (bp : 0<b)
    (supp : ∀ r, Nat.Prime r → r ∣ b → r ∣ m)
    (qr : Nat.Prime q) (gt : 1<m) (hn : 12<m*q) (sf : Squarefree (m*q))
    (off : ¬ (q:ℤ) ∣ P^2-4*Q) (law : ∀ j, (q:ℤ) ∣ U P Q j ↔ b*m ∣ j)
    (pr : Nat.Prime l) (odd : 2<l) (big : l+1<q)
    (cov : Covered (m*q) q l) (nonsq : ¬∃ z : ZMod l, (oriented q:ZMod l) = z^2)
    (a : ℕ) : HasWitness P Q (b*m*q^(a+1)) := by
  let t := b*q^a
  have tp : 0<t := Nat.mul_pos bp (pow_pos qr.pos _)
  have cop := (Nat.squarefree_mul_iff.mp sf).1.pow_right a
  have red (j : ℕ) : (q:ℤ) ∣ U P Q (t*j) ↔ m ∣ j := by
    rw [law,show t*j=b*(q^a*j) by unfold t; ring,mul_dvd_mul_iff_left bp.ne']
    exact ⟨cop.dvd_of_dvd_mul_left, fun d => dvd_mul_of_dvd_right d _⟩
  have unit : ¬(q:ℤ) ∣ U P Q t := by
    simpa [Nat.dvd_one,show m ≠ 1 by omega] using (red 1).not
  have qp : LayerPrimitive.Prime q := Nat.prime_def.mp qr
  obtain ⟨ap,mul,disc⟩ := powerPair hp tp
  have rl (j : ℕ) : (q:ℤ) ∣ U (V P Q t) (Q^t) j ↔ m ∣ j := by
    rw [←red,mul]
    exact ⟨fun d => dvd_mul_of_dvd_right d _,fun d => (qp.zsplit d).resolve_left unit⟩
  have of' : ¬(q:ℤ) ∣ V P Q t ^ 2 - 4*Q^t := by
    rw [disc,sq (U P Q t)]
    exact fun d => (qp.zsplit ((qp.zsplit d).resolve_left off)).elim unit unit
  have h := rankNeighbor (by omega) qr (by omega) of' rl
  have bd : m ≤ q+1 := h.elim
    (fun d => (Nat.le_of_dvd (by omega) d).trans (by omega)) (Nat.le_of_dvd (by omega))
  have ret : ReturnAt (V P Q t) (Q^t) (m*q) q :=
    ⟨⟨qp,dvd_mul_left _ _,LucasTwist.small (by omega : 0<m) rfl bd
       (fun r hr d => (Nat.prime_dvd_prime_iff_eq (Nat.prime_def.mpr hr) qr).mp d)⟩,
      by omega,m,gt,rfl,of',rl,h⟩
  have st : ∀ r, Nat.Prime r → r ∣ t → r ∣ m*q := by
    intro r rp d
    rcases rp.dvd_mul.mp d with y|y
    · exact dvd_mul_of_dvd_left (supp r rp y) _
    · exact dvd_mul_of_dvd_right (rp.dvd_of_dvd_pow y) _
  rw [show b*m*q^(a+1)=t*(m*q) by unfold t; rw [pow_succ];ring,
    powerOdd hp tp (by omega) st]
  exact neighborWitness ap hn sf ret pr odd big cov nonsq

#print axioms neighborPowers
end Granville
