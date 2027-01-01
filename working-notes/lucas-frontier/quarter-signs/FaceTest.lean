import FaceEight
import Mathlib.Data.Nat.Squarefree

namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m : ℕ} {s : List ℕ}
variable {p w : ℕ}

theorem largePrime (pr : Nat.Prime p) (big : 5 ≤ p) : LargeAxis p := by
  refine ⟨Nat.odd_iff.mp (pr.odd_of_ne_two (by omega)),?_,big⟩
  intro h
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero h)
  omega

def Matches (r : ℕ) (x : ZMod 8) : Prop :=
  ((r:ZMod 3) = 1 ∧ (r:ZMod 8) = x) ∨ ((r:ZMod 3) = -1 ∧ (r:ZMod 8) = -x)

theorem detect24 {y : ℤ} (u : (y:ZMod 3) = 1) (v : (y:ZMod 8)^2 = 1)
    (a : r%2=1) (b : r%3 ≠ 0) (sq : SignedSq ((r:ZMod 24)*(y:ZMod 24))) :
    Matches r (y:ZMod 8) := by
  have a8 : (r:ZMod 8)^2 = 1 :=
    (by decide : ∀ x : ZMod 8, x.val%2=1 → x^2=1) _ (by rw [ZMod.val_natCast];simpa using a)
  have b3 : (r:ZMod 3) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun d => b (Nat.mod_eq_zero_of_dvd d)
  obtain ⟨z,e⟩ := sq
  let f := ZMod.castHom (by decide : 3 ∣ 24) (ZMod 3)
  let g := ZMod.castHom (by decide : 8 ∣ 24) (ZMod 8)
  rcases e with e|e
  · have c := congrArg f e
    have d := congrArg g e
    simp only [map_mul,map_natCast,map_intCast,u,mul_one] at c d
    left
    exact ⟨(by decide : ∀ t z : ZMod 3, t ≠ 0 → t=z*z → t=1) _ _ b3 c,
      (by decide +kernel : ∀ t x z : ZMod 8, t^2=1 → x^2=1 → t*x=z*z → t=x) _ _ _ a8 v d⟩
  · have c := congrArg f e
    have d := congrArg g e
    simp only [map_mul,map_natCast,map_intCast,map_neg,u,mul_one] at c d
    right
    exact ⟨(by decide : ∀ t z : ZMod 3, t ≠ 0 → t= -(z*z) → t= -1) _ _ b3 c,
      (by decide +kernel : ∀ t x z : ZMod 8, t^2=1 → x^2=1 → t*x= -(z*z) → t= -x) _ _ _ a8 v d⟩

def PrependTwo (s : List ℕ) (twice : Bool) := if twice then 2::s else s

def ReturnAt (P Q : ℤ) (n r : ℕ) : Prop :=
  Candidate n r ∧ 5 ≤ r ∧ ∃ d, 1 < d ∧ n = d*r ∧ ¬(r:ℤ) ∣ P^2-4*Q ∧
    (∀ j, (r:ℤ) ∣ U P Q j ↔ d ∣ j) ∧ (d ∣ r-1 ∨ d ∣ r+1)

theorem test24 (hp : Admissible P Q) (hn : 12 < n) (sf : Squarefree n)
    (pr : Nat.Prime p) (big : 5 ≤ p) (twice : Bool)
    (en : n = 1*LucasCube.rad (p::PrependTwo s twice))
    (cs : Complete n (p::PrependTwo s twice)) (nd : (p::PrependTwo s twice).Nodup)
    (ne : s ≠ []) (odd : ∀ j ∈ s, j%2=1) (comp : ¬ Nat.Prime n)
    {x : ZMod 8} (ev : (twoFace P Q p s twice:ZMod 8) = x)
    (unit : x^2=1) (diff : x ≠ 1) (bad : ¬HasWitness P Q n) :
    ∃ r, ReturnAt P Q n r ∧ Matches r x := by
  have a := largePrime pr big
  have u : (face P Q p 1 (PrependTwo s twice):ZMod 3) = 1 := twoFace3 hp a ne odd twice
  change (face P Q p 1 (PrependTwo s twice):ZMod 8) = x at ev
  subst x
  rcases faceRestriction hp hn sf en cs nd bad 24 with sq|⟨r,c,sq,ord⟩
  · have h := detect24 (r:=1) u unit (by decide) (by decide) (by simpa using sq)
    rcases h with ⟨_,he⟩|⟨he,_⟩
    · exact (diff (by simpa using he.symm)).elim
    · exact ((by decide : (1:ZMod 3) ≠ -1) (by simpa only [Nat.cast_one] using he)).elim
  have rb : 5 ≤ r := by
    by_contra! l
    have d := c.2.2 p ((cs p).mp (by simp)).2
      (fun d => (by have := (Nat.prime_dvd_prime_iff_eq (Nat.prime_def.mpr c.1) pr).mp d;omega))
    have rp := c.1
    have f : r ≠ 4 := by
      intro h
      rw [h] at rp
      exact (by decide : ¬ Nat.Prime 4) (Nat.prime_def.mpr rp)
    omega
  have ar := largePrime (Nat.prime_def.mpr c.1) rb
  exact ⟨r,⟨c,rb,ord.resolve_left (fun h => comp (h.1.symm ▸ Nat.prime_def.mpr c.1))⟩,
    detect24 u unit ar.1 ar.2.1 sq⟩

#print axioms test24
end Granville
