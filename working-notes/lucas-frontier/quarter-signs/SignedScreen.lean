import ReturnSquare
import Mathlib.Data.Nat.Squarefree

namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m : ℕ} {s : List ℕ}
variable {p w : ℕ}

/-- The index and the sequence fix the correction before any square test. -/
def Correction (P Q : ℤ) (n t : ℕ) : Prop :=
  (t=1 ∧ ¬∃ r, ReturnAt P Q n r) ∨ ReturnAt P Q n t

def oriented (t : ℕ) : ℤ := if t%3=1 then (t:ℤ) else -(t:ℤ)

theorem uniqueCorrection (P Q : ℤ) (hn : 12 < n) :
    ∃! t, Correction P Q n t := by
  by_cases ret : ∃ r, ReturnAt P Q n r
  · obtain ⟨r,h⟩ := ret
    refine ⟨r,.inr h,fun t c => ?_⟩
    rcases c with ⟨_,no⟩|u
    · exact (no ⟨r,h⟩).elim
    · exact unique hn u.1 h.1
  · exact ⟨1,.inl ⟨rfl,ret⟩,fun t c => c.elim And.left (fun h => (ret ⟨t,h⟩).elim)⟩

private lemma orientedSquare {t : ℕ} {z : ℤ} (nt : t%3 ≠ 0) (u : (z:ZMod 3)=1) :
    Square (t*z.natAbs) ↔ ∃ a : ℤ, oriented t*z = a^2 := by
  have eq : (oriented t:ZMod 3) = 1 := by
    have h : (t:ZMod 3) = (↑(t%3):ZMod 3) := by
      rw [ZMod.natCast_eq_natCast_iff]; unfold Nat.ModEq;omega
    unfold oriented
    split
    · rename_i one
      rw [Int.cast_natCast,h,one,Nat.cast_one]
    · rename_i no
      rw [Int.cast_neg,Int.cast_natCast,h,show t%3=2 by omega]
      decide
  have ab : (oriented t*z).natAbs = t*z.natAbs := by
    rw [Int.natAbs_mul]
    unfold oriented
    split <;> simp only [Int.natAbs_neg,Int.natAbs_natCast]
  rw [← ab]
  constructor
  · rintro ⟨a,h⟩
    rcases Int.natAbs_eq (oriented t*z) with e|e
    · exact ⟨a,by rw [e,h,Nat.cast_mul,sq]⟩
    · have bad := congrArg (fun x : ℤ => (x:ZMod 3)) e
      rw [h] at bad
      simp only [Int.cast_mul,eq,u,mul_one,Int.cast_neg,Int.cast_natCast,Nat.cast_mul] at bad
      exact ((by decide : ∀ x : ZMod 3, (1:ZMod 3) ≠ -(x*x)) _ bad).elim
  · rintro ⟨a,h⟩
    exact ⟨a.natAbs,by rw [h,Int.natAbs_pow,sq]⟩

/-- Exact signed square criterion, with arbitrary coefficient parity and root type. -/
theorem signedScreen (hp : Admissible P Q) (hn : 12 < n) (sf : Squarefree n)
    (pr : Nat.Prime p) (big : 5 ≤ p) (twice : Bool)
    (en : n = 1*LucasCube.rad (p::PrependTwo s twice))
    (cs : Complete n (p::PrependTwo s twice)) (nd : (p::PrependTwo s twice).Nodup)
    (ne : s ≠ []) (odd : ∀ j ∈ s, j%2=1) (comp : ¬ Nat.Prime n)
    {t : ℕ} (tc : Correction P Q n t) :
    ¬HasWitness P Q n ↔ ∃ a : ℤ, oriented t * twoFace P Q p s twice = a^2 := by
  have nt : t%3 ≠ 0 := by
    rcases tc with ⟨rfl,_⟩|ret
    · decide
    · exact (largePrime (Nat.prime_def.mpr ret.1.1) ret.2.1).2.1
  rw [← orientedSquare nt (twoFace3 hp (largePrime pr big) ne odd twice)]
  let l := PrependTwo s twice
  have pos (j) (h : j ∈ l) : 0 < j :=
    Nat.zero_lt_of_lt ((cs j).mp (List.mem_cons.mpr (.inr h))).1.1
  obtain ⟨e,lo⟩ := pairedFace (p:=p) hp (by decide : 0 < 1) pos
  change ¬ HasWitness P Q n ↔ Square (t*(face P Q p 1 l).natAbs)
  have c : Square (t*cube P Q 1 (p::l)) ↔ Square (t*(face P Q p 1 l).natAbs) := by
    rw [e,mul_left_comm,dropFactor lo]
  rw [← c]
  constructor
  · intro bad
    by_cases yes : Square (cube P Q 1 (p::l))
    · rcases tc with ⟨rfl,_⟩|ret
      · rwa [one_mul]
      · exact (returnNotSquare hp sf en cs ret yes).elim
    obtain ⟨r,rp,o⟩ := nonsquare_odd yes
    obtain ⟨cand,order⟩ := squarefreeReturn hp hn sf en cs nd bad rp o
    have rb : 5 ≤ r := by
      by_contra! low
      have hl := cand.2.2 p ((cs p).mp (by simp)).2
        (fun d => (by have := (Nat.prime_dvd_prime_iff_eq (Nat.prime_def.mpr rp) pr).mp d;omega))
      have no : r ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ Nat.prime_def.mpr rp)
      omega
    have ret : ReturnAt P Q n r := ⟨cand,rb,
      order.resolve_left (fun h => comp (h.1.symm ▸ Nat.prime_def.mpr rp))⟩
    have same : Candidate n t := tc.elim (fun h => (h.2 ⟨r,ret⟩).elim) (fun h => h.1)
    have obst := (dichotomy (admissibleCp hp) (by decide) hn en cs nd).not.mp bad
    obtain ⟨q,qc,h⟩ := (not_not.mp obst).resolve_left yes
    rwa [unique hn qc same] at h
  · intro sq yes
    apply (dichotomy (admissibleCp hp) (by decide) hn en cs nd).mp yes
    rcases tc with ⟨rfl,_⟩|ret
    · exact .inl (by rwa [one_mul] at sq)
    · exact .inr ⟨t,ret.1,sq⟩

#print axioms uniqueCorrection
#print axioms signedScreen
end Granville
