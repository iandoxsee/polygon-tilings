import TripleTable
import Mathlib.Data.Nat.Squarefree

namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m : ℕ} {s : List ℕ}
variable {p w : ℕ}

lemma slot_cast (big : 5 ≤ p) : (slot p:ZMod 3) = p ∧ (slot p:ZMod 8) = p := by
  constructor <;> rw [ZMod.natCast_eq_natCast_iff] <;> unfold Nat.ModEq slot <;> omega

theorem triplePrime (hp : Admissible P Q) (pr : Nat.Prime p) (big : 5 ≤ p)
    (cls : p%12=5 ∨ p%12=7) (op : P%2=1) (oq : Q%8=5 ∨ Q%8=7)
    (t : Bool) : HasWitness P Q (p * (if t then 6 else 3)) := by
  let d : ℕ := if t then 6 else 3
  have dh : d=3 ∨ d=6 := by unfold d;split <;> simp
  have dp : 0 < d := by omega
  have pos : 12 < p*d := by rcases dh with h|h <;> rw [h] <;> omega
  have p2 := (Nat.coprime_primes pr Nat.prime_two).mpr (by omega)
  have p3 := (Nat.coprime_primes pr Nat.prime_three).mpr (by omega)
  have cop : Nat.Coprime p d := by
    rcases dh with h|h
    · rw [h];exact p3
    · rw [h,show 6=2*3 by decide,Nat.coprime_mul_iff_right]
      exact ⟨p2,p3⟩
  have sf : Squarefree (p*d) := by
    rw [Nat.squarefree_mul cop]
    have s3 := (Nat.prime_iff.mp Nat.prime_three).squarefree
    refine ⟨(Nat.prime_iff.mp pr).squarefree,?_⟩
    rcases dh with h|h
    · rw [h];exact s3
    · rw [h,show 6=2*3 by decide,Nat.squarefree_mul_iff]
      exact ⟨by decide,(Nat.prime_iff.mp Nat.prime_two).squarefree,s3⟩
  have comp : ¬Nat.Prime (p*d) := by
    intro pn
    have eq := (Nat.prime_dvd_prime_iff_eq pr pn).mp (dvd_mul_right _ _)
    rcases dh with h|h <;> rw [h] at eq <;> omega
  have en : p*d = 1*LucasCube.rad (p::PrependTwo [3] t) := by
    cases t <;> simp [d,PrependTwo,LucasCube.rad]
  have nd : (p::PrependTwo [3] t).Nodup := by cases t <;>simp [PrependTwo] <;> omega
  have cs : Complete (p*d) (p::PrependTwo [3] t) := by
    intro r
    constructor
    · intro mem
      have a : Nat.Prime r := by
        cases t <;> simp [PrependTwo] at mem
        · rcases mem with rfl|rfl
          · assumption
          · exact Nat.prime_three
        · rcases mem with rfl|rfl|rfl
          · assumption
          · exact Nat.prime_two
          · exact Nat.prime_three
      refine ⟨Nat.prime_def.mp a,?_⟩
      rw [en,one_mul]
      have div {s : List ℕ} (h : r ∈ s) : r ∣ LucasCube.rad s := by
        induction s with
        | nil => simp at h
        | cons j s ih =>
          rw [LucasCube.rad]
          rcases List.mem_cons.mp h with rfl|m
          · exact dvd_mul_right _ _
          · exact dvd_mul_of_dvd_right (ih m) _
      exact div mem
    · rintro ⟨q,h⟩
      apply hit q _ (by rwa [en,one_mul] at h)
      intro j hj
      cases t <;> simp [PrependTwo] at hj
      · rcases hj with rfl|rfl <;> exact Nat.prime_def.mp (by first | assumption | decide)
      · rcases hj with rfl|rfl|rfl <;> exact Nat.prime_def.mp (by first | assumption | decide)
  have y : (Q:ZMod 8).val=5 ∨ (Q:ZMod 8).val=7 := by
    have e := ZMod.val_intCast (n:=8) Q
    change ((Q:ZMod 8).val:ℤ)=Q%8 at e
    omega
  have z : slot p%12=5 ∨ slot p%12=7 := by unfold slot;omega
  have v := both_table _ _ ((residueParity P).mpr op) y ⟨slot p,by unfold slot;omega⟩
    (by simp [slot]) z t
  by_contra bad
  obtain ⟨r,ret,matchr⟩ := test24 hp pos sf pr big t en cs nd (by simp)
    (by simp) comp (both_eval hp (largePrime pr big) t) v.1 v.2.1 bad
  have rp := Nat.prime_def.mpr ret.1.1
  have eq : r=p := by
    rcases rp.dvd_mul.mp ret.1.2.1 with d1|d2
    · exact (Nat.prime_dvd_prime_iff_eq rp pr).mp d1
    · have lo := ret.2.1
      rcases dh with h|h
      · rw [h] at d2
        have := Nat.le_of_dvd (by decide) d2
        omega
      · rw [h,show 6=2*3 by decide] at d2
        rcases rp.dvd_mul.mp d2 with h2|h3
        · have := Nat.le_of_dvd (by decide) h2;omega
        · have := Nat.le_of_dvd (by decide) h3;omega
  subst r
  apply v.2.2
  change Matches (slot p) _
  unfold Matches
  rw [(slot_cast big).1,(slot_cast big).2]
  exact matchr

#print axioms triplePrime
end Granville
