import NeighborPowers
import ExactRoute
namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m l q p w : ℕ} {s : List ℕ}

variable {k t : ℕ}

/-- Rule out both choices for the correction without testing q against U_m. -/
theorem bothCases (hp : Admissible P Q) (hn : 12<m*q) (sf : Squarefree (m*q))
    (qr : Nat.Prime q) (gt : 1<m) (shift : q=1+2*k*m)
    (pr : Nat.Prime l) (odd : 2<l) (big : l+1<q)
    (cov : Covered (m*q) q l) (nonsq : ¬∃ z : ZMod l, (oriented q:ZMod l) = z^2)
    (rp : Nat.Prime r) (law : ∀ j, (r:ℤ) ∣ U P Q j ↔ m ∣ j)
    (nr : ¬∃ z : ZMod r, (q:ZMod r) = z^2) :
    HasWitness P Q (m*q) := by
  let _ : Fact r.Prime := ⟨rp⟩
  have q5 : 5 ≤ q := by omega
  have kp : 0<k := by by_contra! e; rw [show k=0 by omega] at shift; simp at shift;omega
  have bd : m ≤ q+1 := by nlinarith
  have cand : Candidate (m*q) q :=
    ⟨Nat.prime_def.mp qr,dvd_mul_left _ _,LucasTwist.small (by omega : 0<m) rfl bd
       (fun j hj d => (Nat.prime_dvd_prime_iff_eq (Nat.prime_def.mpr hj) qr).mp d)⟩
  by_cases h : ∃ t, IndexHit P Q (m*q) t
  · obtain ⟨i,f⟩ := h
    have eq := unique hn f.cand cand
    subst i
    rcases f with ret|⟨_,e,_⟩
    · exact neighborWitness hp hn sf ret pr odd big cov nonsq
    · exact (gt.ne (Nat.eq_of_mul_eq_mul_right qr.pos (e.trans (one_mul q).symm)).symm).elim
  obtain ⟨a,ea,ca,na⟩ := squarefreeList sf (by omega : 0<m*q)
  have per := List.perm_cons_erase ((ca q).mpr ⟨cand.1,cand.2.1⟩)
  let s := a.erase q
  have cs : Complete (m*q) (q::s) := fun j => per.mem_iff.symm.trans (ca j)
  have en : m*q=1*LucasCube.rad (q::s) :=
    ea.trans (congrArg (1*·) (LucasCube.perm P Q per).1)
  have hm : LucasCube.rad s = m := by
    rw [one_mul,LucasCube.rad,mul_comm m] at en
    exact (Nat.eq_of_mul_eq_mul_left qr.pos en).symm
  have c3 : Covered (m*q) q 3 := by
    obtain ⟨p,u,pn,ne,po,_⟩ := cov.1
    exact ⟨⟨p,u,pn,ne,po,.inl (by omega)⟩,⟨p,u,pn,ne,po,by omega⟩⟩
  obtain ⟨y,ny,hy⟩ := coveredSquare hp Nat.prime_three (by decide) qr (by omega) cs c3
  have one : (face P Q q 1 s:ZMod 3) = 1 := by
    rw [hy]
    exact (by decide : ∀ u : ZMod 3, u ≠ 0 → u^2=1) y ny
  refine exactRankWitness (l:=r) hp hn sf qr q5 en cs (per.nodup_iff.mp na)
    (.inl ⟨rfl,h⟩) one hm ?_ ?_ ?_ shift ?_
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd,law]
  · rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,law]
    intro d
    have := Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (dvd_refl m)).mp d)
    omega
  · intro j hj hlt
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,law]
    exact Nat.not_dvd_of_pos_of_lt hj hlt
  · simpa only [faceOneRoute,Int.cast_one,Nat.cast_one,mul_one,one_mul] using nr

#print axioms bothCases
end Granville
