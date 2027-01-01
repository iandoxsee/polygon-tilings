import SquarefreeFrontier
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Squarefree

namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m : ℕ} {s : List ℕ}
variable {p w : ℕ}

/-- The odd primorial and the full primorial have no possible returning prime. -/
theorem primorialSizes {k : ℕ} (hk : 7 ≤ k) :
    (∀ r : ℕ, Nat.Prime r → r ∣ primorial k / 2 → r*(r+1) < primorial k / 2) ∧
    (∀ r : ℕ, Nat.Prime r → r ∣ primorial k → r*(r+1) < primorial k) := by
  let a := primorial k / 2
  have lo : 210 ≤ primorial k :=
    (show 210 ≤ primorial 7 by decide +kernel).trans (primorial_mono hk)
  have e : 2*a=primorial k :=
    Nat.mul_div_cancel' (Nat.prime_two.dvd_primorial_iff.mpr (by omega))
  have big : 105 ≤ a := by omega
  have free : ¬2 ∣ a := by
    intro h
    apply Nat.squarefree_iff_prime_squarefree.mp (squarefree_primorial k) 2 Nat.prime_two
    rw [← e]
    exact Nat.mul_dvd_mul_left _ h
  have mem (q) (pr : Nat.Prime q) (le : q ≤ k) (ne : q ≠ 2) : q ∣ a :=
    (pr.dvd_mul.mp (e.symm ▸ pr.dvd_primorial_iff.mpr le : q ∣ 2*a)).resolve_left
      (fun h => ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))
  have main (r : ℕ) (pr : Nat.Prime r) (h : r ∣ a) : r*(r+1) < a := by
    have top : r ≤ k := pr.dvd_primorial_iff.mp (by rw [← e];exact dvd_mul_of_dvd_right h _)
    by_cases small : r ≤ 7
    · exact lt_of_le_of_lt (Nat.mul_le_mul small (by omega : r+1 ≤ 8)) (by omega)
    obtain ⟨m,eq⟩ := h
    have m5 : 5 ∣ m := by
      have p : Nat.Prime 5 := by decide
      have da := mem 5 p (by omega) (by decide)
      rw [eq] at da
      exact (p.dvd_mul.mp da).resolve_left (fun d =>
        (by have := (Nat.prime_dvd_prime_iff_eq p pr).mp d;omega))
    have mp : 0 < m := by by_contra! neg; rw [show m=0 by omega,mul_zero] at eq;omega
    have five := Nat.le_of_dvd mp m5
    rw [eq]
    apply Nat.mul_lt_mul_of_pos_left _ pr.pos
    by_contra! low
    obtain ⟨q,pq,qd⟩ := Nat.exists_prime_and_dvd (by omega : m-2 ≠ 1)
    have qr : q < r := by have := Nat.le_of_dvd (by omega : 0 < m-2) qd;omega
    have ne : q ≠ 2 := by
      intro he
      exact free (by rw [eq];exact dvd_mul_of_dvd_right (by subst q;omega : 2 ∣ m) _)
    have qa := mem q pq (by omega) ne
    rw [eq] at qa
    have qm := (pq.dvd_mul.mp qa).resolve_left (fun d =>
      qr.ne ((Nat.prime_dvd_prime_iff_eq pq pr).mp d))
    have qt := Nat.dvd_sub qm qd
    rw [show m-(m-2)=2 by omega] at qt
    exact ne ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp qt)
  refine ⟨main,?_⟩
  intro r pr h
  rw [← e] at h
  rcases pr.dvd_mul.mp h with d|d
  · rw [(Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d];omega
  · exact (main r pr d).trans_le (by omega)

theorem primorialWitnesses (hp : Admissible P Q) (hq : Q%2=0) (non : Q%8 ≠ 0)
    (k : ℕ) (hk : 7 ≤ k) :
    HasWitness P Q (primorial k / 2) ∧ HasWitness P Q (primorial k) := by
  have e := Nat.mul_div_cancel' (Nat.prime_two.dvd_primorial_iff.mpr (by omega : 2 ≤ k))
  have lo : 210 ≤ primorial k :=
    (show 210 ≤ primorial 7 by decide +kernel).trans (primorial_mono hk)
  have sf := squarefree_primorial k
  have d : primorial k / 2 ∣ primorial k := ⟨2,e.symm.trans (mul_comm _ _)⟩
  have a : TwoOdd (primorial k / 2) := by
    refine ⟨5,3,by decide,by decide,by decide,by decide,?_,?_⟩
    · have h := (show Nat.Prime 5 by decide).dvd_primorial_iff.mpr (by omega : 5 ≤ k)
      omega
    · have h := Nat.prime_three.dvd_primorial_iff.mpr (by omega : 3 ≤ k)
      omega
  have b : TwoOdd (primorial k) := by
    obtain ⟨p,q,u,v,c,l,h,g⟩ := a
    exact ⟨p,q,u,v,c,l,dvd_trans h d,dvd_trans g d⟩
  exact ⟨balancedSquarefree hp (by omega) (sf.squarefree_of_dvd d) a hq non (primorialSizes hk).1,
    balancedSquarefree hp (by omega) sf b hq non (primorialSizes hk).2⟩

#print axioms primorialWitnesses
end Granville
