import SquarefreeRank
import Mathlib.Data.Nat.Squarefree

namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m : ℕ} {s : List ℕ}
variable {p w : ℕ}

/-- Pair across p and remove the entire square on the opposite face. -/
def face (P Q : ℤ) (p w : ℕ) : List ℕ → ℤ
  | [] => U (V P Q w) (Q^w) p
  | a::s => face P Q p w s * face P Q p (w*a) s

theorem pairedFace (hp : Admissible P Q) (hw : 0 < w) (pos : ∀ a ∈ s, 0 < a) :
    cube P Q w (p::s) = (cube P Q w s)^2 * (face P Q p w s).natAbs ∧
      0 < cube P Q w s := by
  induction s generalizing w with
  | nil =>
    simp only [cube,face]
    rw [(powerPair hp hw).2.1,Int.natAbs_mul, sq, mul_assoc]
    exact ⟨rfl,Int.natAbs_pos.mpr (hp.2.2.2.2 _ hw)⟩
  | cons a s ih =>
    have pa := pos a (by simp)
    have rest : ∀ j ∈ s, 0 < j := fun j h => pos j (by simp [h])
    obtain ⟨h,l⟩ := ih hw rest
    obtain ⟨k,v⟩ := ih (Nat.mul_pos hw pa) rest
    rw [cube] at h k
    simp only [cube,face,Int.natAbs_mul]
    refine ⟨?_,Nat.mul_pos l v⟩
    rw [Nat.mul_right_comm w p a, mul_mul_mul_comm, h, k, mul_pow]
    ac_rfl

private theorem removeSquare {a b : ℕ} (ha : 0 < a) (h : Square (a^2*b)) : Square b := by
  obtain ⟨z,e⟩ := h
  rw [← sq] at e
  have d := (Nat.pow_dvd_pow_iff (a:=a) (b:=z) (by decide : 2 ≠ 0)).mp ⟨b,e.symm⟩
  obtain ⟨u,rfl⟩ := d
  rw [mul_pow] at e
  exact ⟨u,(Nat.mul_left_cancel (pow_pos ha _) e).trans (sq u)⟩

def SignedSq {k : ℕ} (x : ZMod k) : Prop := ∃ z : ZMod k, x = z*z ∨ x = -(z*z)

theorem signedCast {x : ℤ} (k : ℕ) (h : Square (r*x.natAbs)) :
    SignedSq ((r:ZMod k)*(x:ZMod k)) := by
  obtain ⟨z,e⟩ := h
  refine ⟨z,?_⟩
  have t := congrArg (fun j : ℕ => (j:ZMod k)) e
  simp only [Nat.cast_mul] at t
  rcases Int.natAbs_eq x with v|v
  · left
    rw [v,Int.cast_natCast,t]
  · right
    rw [v,Int.cast_neg,Int.cast_natCast,mul_neg,t]

theorem faceSquare (hp : Admissible P Q) (hn : 12 < n) (sf : Squarefree n)
    (en : n = 1*LucasCube.rad (p::s)) (cs : Complete n (p::s)) (nd : (p::s).Nodup)
    (bad : ¬HasWitness P Q n) :
    Square (face P Q p 1 s).natAbs ∨
    ∃ r, Candidate n r ∧ Square (r*(face P Q p 1 s).natAbs) ∧
      (n = r ∧ (r:ℤ) ∣ P^2-4*Q ∨
        ∃ d, 1 < d ∧ n = d*r ∧ ¬(r:ℤ) ∣ P^2-4*Q ∧
         (∀ j, (r:ℤ) ∣ U P Q j ↔ d ∣ j) ∧ (d ∣ r-1 ∨ d ∣ r+1)) := by
  have pos (j) (h : j ∈ s) : 0 < j := Nat.zero_lt_of_lt ((cs j).mp (by simp [h])).1.1
  obtain ⟨e,lo⟩ := pairedFace (p := p) hp (by decide : 0 < 1) pos
  by_cases yes : Square (cube P Q 1 (p::s))
  · rw [e] at yes
    left
    exact removeSquare lo yes
  right
  obtain ⟨r,pr,o⟩ := nonsquare_odd yes
  obtain ⟨cand,order⟩ := squarefreeReturn hp hn sf en cs nd bad pr o
  refine ⟨r,cand,?_,order⟩
  have obst := (dichotomy (admissibleCp hp) (by decide) hn en cs nd).not.mp bad
  obtain ⟨q,cq,sq⟩ := (not_not.mp obst).resolve_left yes
  rw [unique hn cq cand,e,mul_left_comm] at sq
  exact removeSquare lo sq

theorem faceRestriction (hp : Admissible P Q) (hn : 12 < n) (sf : Squarefree n)
    (en : n = 1*LucasCube.rad (p::s)) (cs : Complete n (p::s)) (nd : (p::s).Nodup)
    (bad : ¬HasWitness P Q n) (k : ℕ) :
    SignedSq (face P Q p 1 s : ZMod k) ∨
    ∃ r, Candidate n r ∧ SignedSq ((r:ZMod k)*(face P Q p 1 s : ZMod k)) ∧
      (n = r ∧ (r:ℤ) ∣ P^2-4*Q ∨
        ∃ d, 1 < d ∧ n = d*r ∧ ¬(r:ℤ) ∣ P^2-4*Q ∧
         (∀ j, (r:ℤ) ∣ U P Q j ↔ d ∣ j) ∧ (d ∣ r-1 ∨ d ∣ r+1)) := by
  rcases faceSquare hp hn sf en cs nd bad with h|⟨r,c,h,o⟩
  · left
    simpa only [Nat.cast_one,one_mul] using
      (signedCast (r:=1) (x:=face P Q p 1 s) k (by rw [one_mul];exact h))
  exact .inr ⟨r,c,signedCast k h,o⟩

#print axioms faceSquare
#print axioms faceRestriction
end Granville
