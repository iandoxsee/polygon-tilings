import FaceThree
import Mathlib.Data.Nat.Squarefree

namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m : ℕ} {s : List ℕ}
variable {p w : ℕ}

theorem sampleFace (hp : Admissible P Q) (hw : 0 < w) (hm : 0 < m)
    (pos : ∀ j ∈ s, 0 < j) :
    face P Q p (w*m) s = face (V P Q w) (Q^w) p m s := by
  induction s generalizing m with
  | nil => rw [face,face,Vmul hp hw hm,pow_mul]
  | cons j s ih =>
    have o := fun l (h : l ∈ s) => pos l (by simp [h])
    rw [face,face,mul_assoc,ih hm o,ih (Nat.mul_pos hm (pos j (by simp))) o]

theorem faceDouble (hp : Admissible P Q) (pos : ∀ j ∈ s, 0 < j) :
    face P Q p 1 (2::s) =
      face P Q p 1 s * face (P^2-2*Q) (Q^2) p 1 s := by
  have eq : V P Q 2 = P^2-2*Q := by simp [V,sq,mul_comm]
  rw [face,one_mul, ← eq, ← sampleFace hp (by decide) (by decide) pos,mul_one]

lemma doublePair (hp : Admissible P Q) : Admissible (P^2-2*Q) (Q^2) := by
  have eq : V P Q 2 = P^2-2*Q := by simp [V,sq,mul_comm]
  rw [← eq]
  exact (powerPair hp (by decide : 0 < 2)).1

def twoFace (P Q : ℤ) (p : ℕ) (s : List ℕ) (twice : Bool) :=
  face P Q p 1 (if twice then 2::s else s)

theorem twoFace3 (hp : Admissible P Q) (a : LargeAxis p) (ne : s ≠ [])
    (odd : ∀ j ∈ s, j%2=1) (twice : Bool) : (twoFace P Q p s twice : ZMod 3) = 1 := by
  cases twice
  · exact face3 hp a (by decide) ne odd
  · unfold twoFace
    have pos (j) (h : j ∈ s) : 0 < j := by have := odd j h; omega
    simp only [ite_true,faceDouble hp pos,Int.cast_mul, face3 hp a (by decide : 1%2=1) ne odd,
      face3 (doublePair hp) a (by decide : 1%2=1) ne odd,one_mul]

lemma residueParity (x : ℤ) : (x:ZMod 8).val%2 = 1 ↔ x%2 = 1 := by
  have h := ZMod.val_intCast (n:=8) x
  change ((x:ZMod 8).val:ℤ) = x%8 at h
  have t := congrArg (fun z : ℤ => z%2) h
  change ((x:ZMod 8).val:ℤ)%2 = x%8%2 at t
  rw [Int.emod_emod_of_dvd _ (by decide : (2:ℤ) ∣ 8)] at t
  omega

def slot (p : ℕ) := 5+(p-5)%24

lemma axis8 (hp : Admissible P Q) (a : LargeAxis p) :
    (U P Q p:ZMod 8) = (runPair (P:ZMod 8) Q (slot p)).1 := by
  have o : (P:ZMod 8).val%2=1 ∨ (Q:ZMod 8).val%2=1 := by
    rw [residueParity,residueParity]
    by_contra! h
    exact admissibleCp hp 2 (Nat.prime_def.mp Nat.prime_two) (by norm_num;omega) (by norm_num;omega)
  have step (l : ℕ) : runPair (P:ZMod 8) Q (slot p+24*l) = runPair (P:ZMod 8) Q (slot p) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ, ← add_assoc]
      have h := runPeriod (local8 _ _ o) (slot p+24*l-3)
      rw [Nat.add_sub_of_le (by unfold slot;omega)] at h
      exact h.trans ih
  have e := step ((p-5)/24)
  rw [show slot p+24*((p-5)/24) = p by unfold slot; have := a.2.2; omega, runPair_eq] at e
  exact congrArg Prod.fst e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma axisEven (hp : Admissible P Q) (a : LargeAxis p) (hq : Q%2=0) :
    (U P Q p:ZMod 8) = 1-Q := by
  have t : ∀ (x y : ZMod 8), x.val%2=1 → y.val%2=0 → ∀ j : Fin 29,
      5 ≤ j.val → j.val%2=1 → (runPair x y j.val).1=1-y := by decide +kernel
  have o : (P:ZMod 8).val%2=1 := by
    rw [residueParity]
    by_contra h
    exact admissibleCp hp 2 (Nat.prime_def.mp Nat.prime_two) (by norm_num;omega) (by norm_num;omega)
  have e : (Q:ZMod 8).val%2=0 := by have := residueParity Q; omega
  rw [axis8 hp a]
  exact t _ _ o e ⟨slot p,by unfold slot;omega⟩ (by simp [slot]) (by change slot p%2=1; unfold slot; have := a.1; have := a.2.2; omega)

private lemma tail8 (hp : Admissible P Q) (a : LargeAxis p) (hq : Q%2=0)
    (hw : 3 ≤ w) (pos : ∀ j ∈ s, 0 < j) :
    (face P Q p w s:ZMod 8) = 1 := by
  induction s generalizing w with
  | nil =>
    have e : 2 ∣ Q := by omega
    have d : (8:ℤ) ∣ Q^w :=
      dvd_trans (pow_dvd_pow_of_dvd e 3 : (8:ℤ) ∣ Q^3)
        (pow_dvd_pow Q hw)
    have y : (Q^w:ℤ)%2=0 := by omega
    rw [face,axisEven (powerPair hp (by omega : 0 < w)).1 a y,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by norm_num;exact d),sub_zero]
  | cons j s ih =>
    have o := fun l (h : l ∈ s) => pos l (by simp [h])
    rw [face,Int.cast_mul,ih hw o,ih (hw.trans (Nat.le_mul_of_pos_right _ (pos j (by simp)))) o,one_mul]

theorem faceEven (hp : Admissible P Q) (a : LargeAxis p) (hq : Q%2=0)
    (big : ∀ j ∈ s, 3 ≤ j) : (face P Q p 1 s:ZMod 8) = 1-Q := by
  induction s with
  | nil =>
    rw [face,V,pow_one]
    exact axisEven hp a hq
  | cons j s ih =>
    have o := fun l (h : l ∈ s) => big l (by simp [h])
    rw [face,Int.cast_mul,one_mul,ih o,tail8 hp a hq (big j (by simp))
      (fun l h => by have := o l h; omega),mul_one]

theorem twoFaceEven (hp : Admissible P Q) (a : LargeAxis p) (hq : Q%2=0)
    (big : ∀ j ∈ s, 3 ≤ j) (twice : Bool) :
    (twoFace P Q p s twice:ZMod 8) = if twice then 1+(Q:ZMod 8) else 1-(Q:ZMod 8) := by
  cases twice
  · exact faceEven hp a hq big
  · have t : ∀ x : ZMod 8, x.val%2=0 → (1-x)*(1-x^2) = 1+x := by decide
    have pos (j) (h : j ∈ s) : 0 < j := by have := big j h; omega
    have e : Q^2%2=0 := by rw [sq,Int.mul_emod,hq]; simp
    simp only [twoFace,ite_true,faceDouble hp pos,Int.cast_mul,faceEven hp a hq big,
      faceEven (doublePair hp) a e big,Int.cast_pow]
    exact t (Q:ZMod 8) (by have := residueParity Q; omega)

#print axioms twoFaceEven
#print axioms twoFace3
end Granville
