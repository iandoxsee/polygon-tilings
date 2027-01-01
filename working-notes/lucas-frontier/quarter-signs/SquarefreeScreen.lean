import FaceTest
import Mathlib.Data.Nat.Squarefree

namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m : ℕ} {s : List ℕ}
variable {p w : ℕ}

/-- Having at least two distinct odd prime divisors. Order them with p larger. -/
def TwoOdd (n : ℕ) := ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ 3 ≤ q ∧ q < p ∧ p ∣ n ∧ q ∣ n

lemma chooseAxes (sf : Squarefree n) (hn : 12 < n) (h : TwoOdd n) :
    ∃ p s, Nat.Prime p ∧ 5 ≤ p ∧ s ≠ [] ∧ (∀ j ∈ s, j%2=1 ∧ 3 ≤ j) ∧
      n = 1*LucasCube.rad (p::PrependTwo s (decide (2 ∣ n))) ∧
      Complete n (p::PrependTwo s (decide (2 ∣ n))) ∧
      (p::PrependTwo s (decide (2 ∣ n))).Nodup ∧ ¬Nat.Prime n := by
  obtain ⟨p,q,pr,qr,q3,lt,pn,qn⟩ := h
  obtain ⟨l,eq,cs,nd⟩ := squarefreeList sf (by omega : 0 < n)
  have big : 5 ≤ p := by
    have h := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
    omega
  have pp := List.perm_cons_erase ((cs p).mpr ⟨Nat.prime_def.mp pr,pn⟩)
  let t := l.erase p
  have nt := (List.nodup_cons.mp (pp.nodup_iff.mp nd)).2
  have split : ∃ s, t.Perm (PrependTwo s (decide (2 ∣ n))) ∧ 2 ∉ s := by
    by_cases d : 2 ∣ n
    · have mem : 2 ∈ t := (List.mem_cons.mp (pp.mem_iff.mp ((cs 2).mpr
        ⟨Nat.prime_def.mp Nat.prime_two,d⟩))).resolve_left (by omega)
      have e := List.perm_cons_erase mem
      exact ⟨t.erase 2,by simpa [PrependTwo,d] using e,
        (List.nodup_cons.mp (e.nodup_iff.mp nt)).1⟩
    · exact ⟨t,by simp [PrependTwo,d],fun m => d ((cs 2).mp
        (pp.mem_iff.mpr (List.mem_cons.mpr (.inr m)))).2⟩
  obtain ⟨s,e,no⟩ := split
  have per := pp.trans (e.cons p)
  have c : Complete n (p::PrependTwo s (decide (2 ∣ n))) :=
    fun j => per.mem_iff.symm.trans (cs j)
  refine ⟨p,s,pr,big,?_,?_,eq.trans (congrArg (1*·) (LucasCube.perm 0 0 per).1),
    c,per.nodup_iff.mp nd,?_⟩
  · have m := (List.mem_cons.mp ((c q).mpr ⟨Nat.prime_def.mp qr,qn⟩)).resolve_left
      (by omega)
    intro es
    subst s
    by_cases d : 2 ∣ n <;> simp [PrependTwo,d] at m
    omega
  · intro j hj
    have mem : j ∈ PrependTwo s (decide (2 ∣ n)) := by
      unfold PrependTwo; split <;> simp [hj]
    have pj := Nat.prime_def.mpr ((c j).mp (List.mem_cons.mpr (.inr mem))).1
    have j2 : j ≠ 2 := fun e => no (e ▸ hj)
    exact ⟨Nat.odd_iff.mp (pj.odd_of_ne_two j2), by have := pj.two_le;omega⟩
  · intro prime
    have := (Nat.prime_dvd_prime_iff_eq pr prime).mp pn
    have := (Nat.prime_dvd_prime_iff_eq qr prime).mp qn
    omega

/-- One equation on the index and one congruence modulo 24. -/
theorem squarefreeScreen (hp : Admissible P Q) (hn : 12 < n) (sf : Squarefree n)
    (h : TwoOdd n) (hq : Q%2=0) (non : Q%8 ≠ 0) (bad : ¬HasWitness P Q n) :
    ∃ r, ReturnAt P Q n r ∧
      Matches r (if 2 ∣ n then 1+(Q:ZMod 8) else 1-(Q:ZMod 8)) := by
  obtain ⟨p,s,pr,big,ne,all,en,cs,nd,comp⟩ := chooseAxes sf hn h
  have table : ∀ x : ZMod 8, x.val%2=0 → x.val ≠ 0 →
      ∀ t : Bool, let y := if t then 1+x else 1-x; y^2=1 ∧ y ≠ 1 := by decide
  have o : (Q:ZMod 8).val%2=0 := by have := residueParity Q;omega
  have z : (Q:ZMod 8).val ≠ 0 := by
    have e := ZMod.val_intCast (n:=8) Q
    change ((Q:ZMod 8).val:ℤ)=Q%8 at e
    omega
  have a := table _ o z (decide (2 ∣ n))
  have r := test24 hp hn sf pr big _ en cs nd ne (fun j hj => (all j hj).1) comp
    (twoFaceEven hp (largePrime pr big) hq (fun j hj => (all j hj).2) _)
    a.1 a.2 bad
  simpa only [decide_eq_true_eq] using r

#print axioms squarefreeScreen
end Granville
