import RamifiedOnce
import Mathlib.Data.Nat.Squarefree

namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m : ℕ} {s : List ℕ}
variable {p w : ℕ}

def Adjust (P Q : ℤ) (n t : ℕ) : Prop :=
  (t=1 ∧ ¬∃ r, IndexHit P Q n r) ∨ IndexHit P Q n t

theorem uniqueAdjust (P Q : ℤ) (hn : 12 < n) :
    ∃! t, Adjust P Q n t := by
  by_cases ret : ∃ r, IndexHit P Q n r
  · obtain ⟨r,h⟩ := ret
    refine ⟨r,.inr h,fun t c => ?_⟩
    rcases c with ⟨_,no⟩|u
    · exact (no ⟨r,h⟩).elim
    · exact unique hn u.cand h.cand
  · exact ⟨1,.inl ⟨rfl,ret⟩,fun t c => c.elim And.left (fun h => (ret ⟨t,h⟩).elim)⟩

theorem axisExists (hn : 12 < n) (sf : Squarefree n) :
    ∃ p s, Nat.Prime p ∧ 5 ≤ p ∧ n = 1*LucasCube.rad (p::s) ∧
      Complete n (p::s) ∧ (p::s).Nodup := by
  obtain ⟨l,en,cs,nd⟩ := squarefreeList sf (by omega : 0<n)
  have ex : ∃ p ∈ l, 5 ≤ p := by
    by_contra! h
    have sub : l ⊆ [2,3] := by
      intro p mem
      have f := ((cs p).mp mem).1
      have := f.1
      have lp := h p mem
      have ne : p ≠ 4 := fun he => (by decide : ¬Nat.Prime 4)
        (he ▸ Nat.prime_def.mpr f)
      simp;omega
    have div : LucasCube.rad l ∣ 6 := by
      have rp (s : List ℕ) : LucasCube.rad s = s.prod := by
        induction s with
        | nil => rfl
        | cons j s ih => simp [LucasCube.rad,ih]
      rw [rp]
      have le : l.toFinset ⊆ ({2,3}:Finset ℕ) := by
        intro x hx;simpa using sub (List.mem_toFinset.mp hx)
      have v := Finset.prod_dvd_prod_of_subset _ _ id le
      rw [List.prod_toFinset id nd,List.map_id] at v
      simpa using v
    rw [one_mul] at en
    rw [← en] at div
    have := Nat.le_of_dvd (by decide) div
    omega
  obtain ⟨p,mem,big⟩ := ex
  have per := List.perm_cons_erase mem
  exact ⟨p,l.erase p,Nat.prime_def.mpr ((cs p).mp mem).1,big,
    en.trans (congrArg (1*·) (LucasCube.perm 0 0 per).1),
    fun r => per.mem_iff.symm.trans (cs r),per.nodup_iff.mp nd⟩

lemma faceUnit (hp : Admissible P Q) (a : LargeAxis p) (pw : 0<w)
    (pos : ∀ j ∈ s, 0<j) : (face P Q p w s:ZMod 3)^2=1 := by
  induction s generalizing w with
  | nil => rw [face];exact axis3 (powerPair hp pw).1 a
  | cons j s ih =>
    have h := fun i (hi : i ∈ s) => pos i (by simp [hi])
    rw [face,Int.cast_mul,mul_pow,ih pw h,ih (Nat.mul_pos pw (pos j (by simp))) h,one_mul]

def orient3 (z : ℤ) : ℤ := if (z:ZMod 3)=1 then z else -z

lemma signedOne {z : ℤ} (f : (z:ZMod 3)^2=1) :
    Square z.natAbs ↔ ∃ a : ℤ, orient3 z = a^2 := by
  have eq : (orient3 z:ZMod 3)=1 := by
    unfold orient3
    split
    · assumption
    · rename_i e
      rw [Int.cast_neg]
      exact (by decide : ∀ x : ZMod 3, x^2=1 → x ≠ 1 → -x=1) _ f e
  have ab : (orient3 z).natAbs = z.natAbs := by
    unfold orient3;split <;>simp
  rw [← ab]
  constructor
  · rintro ⟨a,h⟩
    rcases Int.natAbs_eq (orient3 z) with e|e
    · exact ⟨a,by rw [e,h,Nat.cast_mul,sq]⟩
    · have bad := congrArg (fun x : ℤ => (x:ZMod 3)) e
      rw [h] at bad
      simp only [eq,Int.cast_mul,Int.cast_neg,Int.cast_natCast,Nat.cast_mul] at bad
      exact ((by decide : ∀ x : ZMod 3, (1:ZMod 3) ≠ -(x*x)) _ bad).elim
  · rintro ⟨a,h⟩
    exact ⟨a.natAbs,by rw [h,Int.natAbs_pow,sq]⟩

/-- Every squarefree index has a single signed square test. Any prime
axis above 3 may be selected. The correction is independent of this choice. -/
theorem oneSquare (hp : Admissible P Q) (hn : 12 < n) (sf : Squarefree n)
    (pr : Nat.Prime p) (big : 5 ≤ p)
    (en : n = 1*LucasCube.rad (p::s)) (cs : Complete n (p::s)) (nd : (p::s).Nodup)
    {t : ℕ} (tc : Adjust P Q n t) :
    ¬HasWitness P Q n ↔ ∃ a : ℤ, orient3 (t * face P Q p 1 s) = a^2 := by
  have pos (j) (h : j ∈ s) : 0 < j :=
    Nat.zero_lt_of_lt ((cs j).mp (List.mem_cons.mpr (.inr h))).1.1
  have large (r) (cand : Candidate n r) : 5 ≤ r := by
    by_contra! low
    have hl := cand.2.2 p ((cs p).mp (by simp)).2
      (fun d => (by have := (Nat.prime_dvd_prime_iff_eq (Nat.prime_def.mpr cand.1) pr).mp d;omega))
    have no : r ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ Nat.prime_def.mpr cand.1)
    omega
  have unit : ((↑((t:ℤ)*face P Q p 1 s)):ZMod 3)^2 = 1 := by
    rw [Int.cast_mul,Int.cast_natCast,mul_pow,faceUnit hp (largePrime pr big) (by decide) pos,mul_one]
    rcases tc with ⟨rfl,_⟩|hi
    · simp
    · have nz : (t:ZMod 3) ≠ 0 := by
        rw [Ne,ZMod.natCast_eq_zero_iff]
        exact fun h => (largePrime (Nat.prime_def.mpr hi.cand.1) (large _ hi.cand)).2.1
          (Nat.mod_eq_zero_of_dvd h)
      exact (by decide : ∀ x : ZMod 3, x ≠ 0 → x^2=1) _ nz
  obtain ⟨e,lo⟩ := pairedFace (p:=p) hp (by decide : 0 < 1) pos
  have c : Square (t*cube P Q 1 (p::s)) ↔ Square (t*(face P Q p 1 s).natAbs) := by
    rw [e,mul_left_comm,dropFactor lo]
  rw [← signedOne unit,Int.natAbs_mul,Int.natAbs_natCast,← c]
  constructor
  · intro bad
    by_cases yes : Square (cube P Q 1 (p::s))
    · rcases tc with ⟨rfl,_⟩|hi
      · rwa [one_mul]
      · exact (indexNotSquare hp hn sf en cs hi yes).elim
    obtain ⟨r,rp,o⟩ := nonsquare_odd yes
    obtain ⟨cand,order⟩ := squarefreeReturn hp hn sf en cs nd bad rp o
    have hi : IndexHit P Q n r := order.elim (fun h => Or.inr ⟨cand,h⟩)
      (fun h => Or.inl ⟨cand,large _ cand,h⟩)
    have same : Candidate n t := tc.elim (fun h => (h.2 ⟨r,hi⟩).elim) IndexHit.cand
    have obst := (dichotomy (admissibleCp hp) (by decide) hn en cs nd).not.mp bad
    obtain ⟨q,qc,h⟩ := (not_not.mp obst).resolve_left yes
    rwa [unique hn qc same] at h
  · intro sq yes
    apply (dichotomy (admissibleCp hp) (by decide) hn en cs nd).mp yes
    rcases tc with ⟨rfl,_⟩|hi
    · exact .inl (by rwa [one_mul] at sq)
    · exact .inr ⟨t,hi.cand,sq⟩

#print axioms axisExists
#print axioms uniqueAdjust
#print axioms oneSquare
end Granville
