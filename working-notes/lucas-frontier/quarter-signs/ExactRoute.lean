import OneSquare
import LucasLift

namespace Granville
open LayerPrimitive LucasCube LucasTwist

variable {P Q : ℤ} {p m w k r l n : ℕ} {s : List ℕ} [Fact l.Prime]

/-- The last leaf of the product must be treated before reduction. -/
private lemma topLeaf (hp : Admissible P Q) (hm : 0 < m)
    (zero : (U P Q m:ZMod l) = 0) (unit : (U P Q (m+1):ZMod l) ≠ 0)
    (shift : p = r + 2*k*m) :
    ∃ u : ZMod l, u ≠ 0 ∧
      (r:ZMod l) * (U (V P Q m) (Q^m) p:ZMod l) =
        p * (U (V P Q m) (Q^m) r:ZMod l) * u^2 := by
  have leaf (a : ℕ) : (U (V P Q m) (Q^m) a:ZMod l) * (U P Q (m+1):ZMod l) =
      (a:ZMod l)*(U P Q (m+1):ZMod l)^a := by
    obtain ⟨z,x,y,eq,_,e⟩ := LucasLift.linear P Q m a
    rw [(powerPair hp hm).2.1] at eq
    have h := mul_left_cancel₀ (hp.2.2.2.2 _ hm) eq
    have c := congrArg (fun x : ℤ => (x:ZMod l)) e
    simpa only [Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_pow,zero,zero_mul,
      add_zero,h] using c
  refine ⟨(U P Q (m+1):ZMod l)^(k*m),pow_ne_zero _ unit,?_⟩
  apply mul_right_cancel₀ unit
  rw [mul_assoc, leaf, mul_right_comm _ (_^2), mul_assoc (p:ZMod l),
    leaf, show (U P Q (m+1):ZMod l)^p =
      (U P Q (m+1):ZMod l)^r * ((U P Q (m+1):ZMod l)^(k*m))^2 by
        rw [shift,pow_add,← pow_mul,show k*m*2 = 2*k*m by ring]]
  ring

private lemma lowerLeaf (hp : Admissible P Q) (hw : 0 < w)
    (zero : (U P Q m:ZMod l) = 0) (unit : (U P Q (m+1):ZMod l) ≠ 0)
    (shift : p = r + 2*k*m) (early : (U P Q w:ZMod l) ≠ 0) :
    ∃ u : ZMod l, u ≠ 0 ∧ (U (V P Q w) (Q^w) p:ZMod l) =
        (U (V P Q w) (Q^w) r:ZMod l) * u^2 := by
  obtain ⟨z,x,y,eq,h,_⟩ := LucasLift.linear P Q m (w*k*2)
  have e : U P Q w * U (V P Q w) (Q^w) p =
      U P Q (w*r) * (U P Q (m+1)^(w*k*2)+U P Q m*x) +
        U P Q m*z * (U P Q (w*r+1)-P*U P Q (w*r)) := by
    rw [← (powerPair hp hw).2.1,show w*p=w*r+m*(w*k*2) by rw [shift]; ring,
      LucasLift.step,h,eq]
  rw [(powerPair hp hw).2.1 r] at e
  have c := congrArg (fun x : ℤ => (x:ZMod l)) e
  simp only [Int.cast_mul,Int.cast_add,Int.cast_pow,zero,zero_mul,add_zero,pow_mul
      (U P Q (m+1):ZMod l) (w*k),mul_assoc (U P Q w:ZMod l)] at c
  exact ⟨(U P Q (m+1):ZMod l)^(w*k),pow_ne_zero _ unit,mul_left_cancel₀ early c⟩

/-- Transport from one multiplier to another at an exact rank. -/
theorem exactTransport (hp : Admissible P Q) (hw : 0 < w)
    (zero : (U P Q m:ZMod l) = 0) (unit : (U P Q (m+1):ZMod l) ≠ 0)
    (early : ∀ j, 0 < j → j < m → (U P Q j:ZMod l) ≠ 0)
    (shift : p = r + 2*k*m)
    (pos : ∀ a ∈ s, 1 < a) (bound : w*LucasCube.rad s ≤ m) :
    ∃ u : ZMod l, u ≠ 0 ∧
      (if w*LucasCube.rad s = m then (r:ZMod l) else 1) * (face P Q p w s:ZMod l) =
      (if w*LucasCube.rad s = m then (p:ZMod l) else 1) * (face P Q r w s:ZMod l) * u^2 := by
  induction s generalizing w with
  | nil =>
    simp only [face,LucasCube.rad,mul_one] at bound ⊢
    rcases bound.eq_or_lt with e | e
    · subst w
      simp only [ite_true]
      exact topLeaf hp hw zero unit shift
    · simp only [ite_eq_right e.ne,one_mul]
      exact lowerLeaf hp hw zero unit shift (early w hw e)
  | cons a s ih =>
    have pa := pos a (by simp)
    have ps := fun j (h : j ∈ s) => pos j (by simp [h])
    have pr : 0 < LucasCube.rad s := by
      clear ih bound pos
      induction s with
      | nil => exact Nat.zero_lt_one
      | cons j t ht =>
        exact Nat.mul_pos (lt_trans Nat.zero_lt_one (ps j (by simp)))
          (ht fun i h => ps i (by simp [h]))
    rw [LucasCube.rad, ← mul_assoc] at bound
    have lt : w*LucasCube.rad s < m := by
      apply lt_of_lt_of_le _ bound
      exact Nat.mul_lt_mul_of_pos_right (by simpa using Nat.mul_lt_mul_of_pos_left pa hw) pr
    obtain ⟨u,nu,hu⟩ := ih hw ps lt.le
    obtain ⟨v,nv,hv⟩ := ih (Nat.mul_pos hw (by omega : 0<a)) ps bound
    simp only [ite_eq_right lt.ne,one_mul] at hu
    refine ⟨u*v,mul_ne_zero nu nv,?_⟩
    simp only [face,LucasCube.rad,← mul_assoc w a,Int.cast_mul,hu]
    rw [mul_left_comm, hv]
    ring

/-- A short representative of p modulo 2m suffices. The orientation is
supplied separately, for example by twoFace3 for two odd prime factors. -/
theorem exactRankWitness (hp : Admissible P Q) (hn : 12 < n) (sf : Squarefree n)
    (pr : Nat.Prime p) (big : 5 ≤ p)
    (en : n = 1*LucasCube.rad (p::s)) (cs : Complete n (p::s)) (nd : (p::s).Nodup)
    (tc : Adjust P Q n 1) (orient : (face P Q p 1 s:ZMod 3) = 1)
    (hm : LucasCube.rad s = m)
    (zero : (U P Q m:ZMod l) = 0) (unit : (U P Q (m+1):ZMod l) ≠ 0)
    (early : ∀ j, 0 < j → j < m → (U P Q j:ZMod l) ≠ 0)
    (shift : p = r + 2*k*m)
    (obs : ¬∃ z : ZMod l, (r:ZMod l)*p*(face P Q r 1 s:ZMod l) = z^2) :
    HasWitness P Q n := by
  by_contra bad
  obtain ⟨a,e⟩ := (oneSquare hp hn sf pr big en cs nd tc).mp bad
  simp only [Nat.cast_one,one_mul,orient3,orient,ite_true] at e
  have pos (j) (h : j ∈ s) : 1 < j :=
    ((cs j).mp (List.mem_cons.mpr (.inr h))).1.1
  have he : 1*LucasCube.rad s = m := by rw [one_mul,hm]
  obtain ⟨u,nu,hu⟩ := exactTransport hp (by decide : 0 < 1) zero unit early shift pos he.le
  simp only [he,ite_true,e,Int.cast_pow] at hu
  apply obs
  refine ⟨r*(a:ZMod l)/u,?_⟩
  rw [div_pow,eq_div_iff (pow_ne_zero 2 nu)]
  rw [mul_assoc (r:ZMod l) (p:ZMod l),mul_assoc,←hu]
  ring


/-- A directly checkable criterion when p is the largest axis. -/
theorem largestRankWitness (hp : Admissible P Q) (hn : 12 < n) (sf : Squarefree n)
    (pr : Nat.Prime p) (big : 5 ≤ p) (twice : Bool)
    (en : n = 1*LucasCube.rad (p::PrependTwo s twice)) (cs : Complete n (p::PrependTwo s twice))
    (nd : (p::PrependTwo s twice).Nodup) (ne : s ≠ []) (odd : ∀ j ∈ s, j%2=1)
    (largest : ∀ j ∈ PrependTwo s twice, j+1 < p)
    (hm : LucasCube.rad (PrependTwo s twice) = m) (gt : 1<m)
    (miss : ¬(p:ℤ) ∣ U P Q m ∨ p+1<m)
    (zero : (U P Q m:ZMod l) = 0) (unit : (U P Q (m+1):ZMod l) ≠ 0)
    (early : ∀ j, 0 < j → j < m → (U P Q j:ZMod l) ≠ 0)
    (shift : p = r + 2*k*m)
    (obs : ¬∃ z : ZMod l, (r:ZMod l)*p*(face P Q r 1 (PrependTwo s twice):ZMod l) = z^2) :
    HasWitness P Q n := by
  refine exactRankWitness hp hn sf pr big en cs nd ?_
    (twoFace3 hp (largePrime pr big) ne odd twice) hm zero unit early shift obs
  refine Or.inl ⟨rfl,?_⟩
  rintro ⟨q,hit⟩
  have c := hit.cand
  have eq : n=m*p := by rw [en,one_mul,LucasCube.rad,hm,mul_comm]
  have same : q=p := by
    rcases List.mem_cons.mp ((cs q).mpr ⟨c.1,c.2.1⟩) with h|h
    · exact h
    have low := largest q h
    have up := c.2.2 p (by rw [eq];exact dvd_mul_left _ _)
      (LucasTwist.distinct c.1 (Nat.prime_def.mp pr) (by omega))
    omega
  subst q
  rcases hit with ⟨_,_,d,_,e,_,law,div⟩|⟨_,e,_⟩
  · have dm := Nat.eq_of_mul_eq_mul_right pr.pos (e.symm.trans eq)
    subst d
    rcases miss with h|h
    · exact h ((law _).mpr (dvd_refl _))
    rcases div with h'|h'
    · have := Nat.le_of_dvd (by omega : 0<p-1) h'; omega
    · have := Nat.le_of_dvd (by omega : 0<p+1) h'; omega
  · have : 1*p=m*p := by rw [one_mul,←eq,e]
    have := Nat.eq_of_mul_eq_mul_right pr.pos this
    omega


lemma faceOneRoute (P Q : ℤ) (w : ℕ) (s : List ℕ) :
    face P Q 1 w s = 1 := by
  induction s generalizing w with
  | nil => rfl
  | cons j s ih => rw [face,ih,ih,one_mul]

/-- At residue 1 there is no short product left to compute. -/
theorem rankNonresidue (hp : Admissible P Q) (hn : 12 < n) (sf : Squarefree n)
    (pr : Nat.Prime p) (big : 5 ≤ p) (twice : Bool)
    (en : n = 1*LucasCube.rad (p::PrependTwo s twice)) (cs : Complete n (p::PrependTwo s twice))
    (nd : (p::PrependTwo s twice).Nodup) (ne : s ≠ []) (odd : ∀ j ∈ s, j%2=1)
    (largest : ∀ j ∈ PrependTwo s twice, j+1 < p)
    (hm : LucasCube.rad (PrependTwo s twice) = m) (gt : 1<m)
    (miss : ¬(p:ℤ) ∣ U P Q m)
    (zero : (U P Q m:ZMod l) = 0) (unit : (U P Q (m+1):ZMod l) ≠ 0)
    (early : ∀ j, 0 < j → j < m → (U P Q j:ZMod l) ≠ 0)
    (shift : p = 1 + 2*k*m)
    (obs : ¬∃ z : ZMod l, (p:ZMod l) = z^2) :
    HasWitness P Q n := by
  refine largestRankWitness hp hn sf pr big twice en cs nd ne odd largest hm gt
    (.inl miss) zero unit early shift ?_
  simpa only [faceOneRoute,Int.cast_one,Nat.cast_one,mul_one,one_mul] using obs

#print axioms rankNonresidue
#print axioms largestRankWitness
#print axioms exactTransport
#print axioms exactRankWitness
end Granville

