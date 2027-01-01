import TriplePrime
import Mathlib.Data.Nat.Squarefree

namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m : ℕ} {s : List ℕ}
variable {p w : ℕ}

private lemma traceParity (op : P%2=1) (oq : Q%2=1) (l : ℕ) :
    V P Q l%2 = if l%3=0 then 0 else 1 := by
  match l with
  | 0 => rfl
  | 1 => exact op
  | j+2 =>
    rw [V,Int.sub_emod,Int.mul_emod,Int.mul_emod Q,op,oq,traceParity op oq (j+1),
      traceParity op oq j]
    split_ifs <;> omega

private lemma powerEight (oq : Q%8=5 ∨ Q%8=7) (k : ℕ) (hk : k%2=1) :
    Q^k%8=Q%8 := by
  match k with
  | 0 => omega
  | 1 => simp
  | j+2 =>
    rw [pow_add,sq,Int.mul_emod,Int.mul_emod Q Q,powerEight oq j (by omega)]
    rcases oq with h|h <;> rw [h] <;> decide

/-- The exponent can be arbitrary. Both signs of the discriminant are allowed. -/
theorem tripleTower (hp : Admissible P Q) (pr : Nat.Prime p)
    (cls : p%12=5 ∨ p%12=7) (op : P%2=1) (oq : Q%8=5 ∨ Q%8=7)
    (e : ℕ) (pos : 0 < e) :
    HasWitness P Q (3*p^e) ∧ HasWitness P Q (6*p^e) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have big : 5 ≤ p := by omega
  have w : 0 < p^j := pow_pos pr.pos _
  have odd : p^j%2=1 := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega)).pow
  have nd : p^j%3 ≠ 0 := by
    intro h
    have d := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d
    omega
  have a : V P Q (p^j)%2=1 := by rw [traceParity op (by omega),ite_eq_right nd]
  have b : (Q^(p^j))%8=5 ∨ (Q^(p^j))%8=7 := by rw [powerEight oq _ odd];exact oq
  have goal (t : Bool) : HasWitness P Q ((if t then 6 else 3)*p^(j+1)) := by
    rw [pow_succ,mul_comm, mul_assoc]
    apply (powerOdd hp w (by split <;> omega : 1 < p*(if t then 6 else 3)) ?_).mpr
    · exact triplePrime (powerPair hp w).1 pr big cls a b t
    · intro q pri d
      exact dvd_mul_of_dvd_left (pri.dvd_of_dvd_pow d) _
  exact ⟨goal false,goal true⟩

#print axioms tripleTower
end Granville
