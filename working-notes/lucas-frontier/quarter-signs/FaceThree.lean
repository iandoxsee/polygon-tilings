import CleanFace
import Local24
import Mathlib.Data.Nat.Squarefree

namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m : ℕ} {s : List ℕ}
variable {p w : ℕ}

lemma Vmul (hp : Admissible P Q) (hw : 0 < w) (hm : 0 < m) :
    V P Q (w*m) = V (V P Q w) (Q^w) m := by
  obtain ⟨ap,e,_⟩ := powerPair hp hw
  have eq (A B : ℤ) : U A B 2 = A := by simp [U]
  have u := (powerPair hp (Nat.mul_pos hw hm)).2.1 2
  rw [mul_assoc, e (m*2), (powerPair ap hm).2.1, ← mul_assoc, ← e m,eq,eq] at u
  exact (mul_left_cancel₀ (hp.2.2.2.2 _ (Nat.mul_pos hw hm)) u).symm

private lemma trace3 (P Q : ℤ) (w : ℕ) (hw : w%2=1) :
    (V P Q w:ZMod 3)^2 = (P:ZMod 3)^2 ∧
    ((P:ZMod 3)^2-2*Q ≠ 0 → (V P Q w:ZMod 3) = P) := by
  match w with
  | 0 | 2 => omega
  | 1 => simp [V]
  | 3 =>
    simp only [V,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    exact (by decide : ∀ a b : ZMod 3,
      (a*(a*a-b*2)-b*a)^2=a^2 ∧ (a^2-2*b ≠ 0 → a*(a*a-b*2)-b*a=a)) _ _
  | j+4 =>
    have e : V P Q (j+4) = (P^2-2*Q)*V P Q (j+2)-Q^2*V P Q j := by
      simp only [V]
      ring
    rw [e]
    push_cast
    have step : ∀ a b x y : ZMod 3, x^2=a^2 ∧ (a^2-2*b ≠ 0 → x=a) →
        y^2=a^2 ∧ (a^2-2*b ≠ 0 → y=a) →
        ((a^2-2*b)*y-b^2*x)^2=a^2 ∧
          (a^2-2*b ≠ 0 → (a^2-2*b)*y-b^2*x=a) := by decide +kernel
    exact step _ _ _ _ (trace3 P Q j (by omega)) (trace3 P Q (j+2) (by omega))

lemma oddPower3 (Q : ℤ) {w : ℕ} (hw : w%2=1) : ((Q^w:ℤ):ZMod 3) = Q := by
  rw [Int.cast_pow]
  match w with
  | 0 => omega
  | 1 => simp
  | j+2 =>
    have h := oddPower3 Q (w:=j) (by omega)
    rw [Int.cast_pow] at h
    rw [pow_add,h]
    exact (by decide : ∀ a : ZMod 3, a*a^2 = a) _

def LargeAxis (p : ℕ) := p%2=1 ∧ p%3 ≠ 0 ∧ 5 ≤ p

theorem axis3 (hp : Admissible P Q) (a : LargeAxis p) :
    (U P Q p:ZMod 3)^2 = 1 := by
  have good : (P:ZMod 3) ≠ 0 ∨ (Q:ZMod 3) ≠ 0 := by
    by_contra! h
    exact admissibleCp hp 3 (Nat.prime_def.mp Nat.prime_three)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.1)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.2)
  rw [runAt (local3 _ _ good) rfl rfl p (by have := a.1; omega)]
  have table : ∀ (x y : ZMod 3) (j : Fin 24), (x ≠ 0 ∨ y ≠ 0) →
      j.val%2=1 → j.val%3 ≠ 0 → (runPair x y j.val).1^2 = 1 := by decide +kernel
  exact table _ _ ⟨p%24,by omega⟩ good (by simpa using a.1) (by simpa using a.2.1)

lemma atom3 (a : LargeAxis p) (hw : w%2=1) :
    (U (V P Q w) (Q^w) p:ZMod 3) = (U P Q p:ZMod 3) :=
  oddEq (trace3 _ _ w hw).1 (oddPower3 _ hw) p a.1

/-- A product over a nonempty cube of odd multipliers. -/
theorem face3 (hp : Admissible P Q) (a : LargeAxis p) (hw : w%2=1)
    (ne : s ≠ []) (odd : ∀ j ∈ s, j%2=1) :
    (face P Q p w s:ZMod 3) = 1 := by
  induction s generalizing w with
  | nil => contradiction
  | cons j s ih =>
    have hj := odd j (by simp)
    have e : w*j%2=1 := by rw [Nat.mul_mod,hw,hj]
    rw [face,Int.cast_mul]
    by_cases ns : s = []
    · subst s
      rw [face,face,atom3 a hw,atom3 a e,← sq,axis3 hp a]
    · have o := fun l (h : l ∈ s) => odd l (by simp [h])
      rw [ih hw ns o,ih e ns o,one_mul]

#print axioms face3
end Granville
