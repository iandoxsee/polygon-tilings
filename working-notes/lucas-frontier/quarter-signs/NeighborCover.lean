import PairLeaves
namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m l q p w : ℕ} {s : List ℕ}

def UnitSquare {l : ℕ} (x : ZMod l) := ∃ a : ZMod l, a ≠ 0 ∧ x=a^2

lemma UnitSquare.mul [Fact l.Prime] {a b : ZMod l}
    (h : UnitSquare a) (k : UnitSquare b) : UnitSquare (a*b) := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := k
  exact ⟨x*y,mul_ne_zero hx hy,(mul_pow x y 2).symm⟩

lemma pairAcross (hp : Admissible P Q) (pr : Nat.Prime l) (odd : 2 < l)
    (qr : Nat.Prime q) (big : l+1 < q) (po : p%2=1) (lock : Locked P Q l p)
    (hw : 0<w) (pos : ∀ j ∈ s, 0<j) :
    UnitSquare ((face P Q q w s:ZMod l) * (face P Q q (w*p) s:ZMod l)) := by
  let _ : Fact l.Prime := ⟨pr⟩
  induction s generalizing w with
  | nil =>
    have pp : 0<p := by omega
    have hw' := (powerPair hp hw).1
    rw [face,face,Vmul hp hw pp,pow_mul]
    obtain ⟨z,e⟩ := lockedPair hw' qr (by omega) po (sampleLocked hp hw pr lock)
    refine ⟨z,?_,e⟩
    have u := mul_ne_zero (axisUnit hw' pr odd qr big)
      (axisUnit (powerPair hw' pp).1 pr odd qr big)
    intro eq
    apply u
    rw [e,eq];simp
  | cons j s ih =>
    have ps := fun i (hi : i ∈ s) => pos i (by simp [hi])
    rw [face,face,Int.cast_mul,Int.cast_mul,Nat.mul_right_comm w p j,mul_mul_mul_comm]
    exact (ih hw ps).mul (ih (Nat.mul_pos hw (pos j (by simp))) ps)

theorem lockSquare (hp : Admissible P Q) (pr : Nat.Prime l) (odd : 2 < l)
    (qr : Nat.Prime q) (big : l+1 < q) (po : p%2=1) (lock : Locked P Q l p)
    (hw : 0<w) (pos : ∀ j ∈ s, 0<j) (mem : p ∈ s) :
    UnitSquare (face P Q q w s:ZMod l) := by
  let _ : Fact l.Prime := ⟨pr⟩
  induction s generalizing w with
  | nil => contradiction
  | cons j s ih =>
    have ps := fun i (hi : i ∈ s) => pos i (by simp [hi])
    rw [face,Int.cast_mul]
    rcases List.mem_cons.mp mem with eq|m
    · subst j
      exact pairAcross hp pr odd qr big po lock hw ps
    exact (ih hw ps m).mul (ih (Nat.mul_pos hw (pos j (by simp))) ps m)

/-- A different prime may be chosen on each side. -/
def CoversAt (n q d : ℕ) : Prop :=
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ p ≠ q ∧ p%2=1 ∧ (d ∣ p-1 ∨ d ∣ p+1)

def Covered (n q l : ℕ) := CoversAt n q (l-1) ∧ CoversAt n q (l+1)

theorem coveredSquare (hp : Admissible P Q) (pr : Nat.Prime l) (odd : 2 < l)
    (qr : Nat.Prime q) (big : l+1 < q) (cs : Complete n (q::s))
    (cov : Covered n q l) : UnitSquare (face P Q q 1 s:ZMod l) := by
  have alt : ∃ d, CoversAt n q d ∧
      ((l:ℤ) ∣ Q ∨ (l:ℤ) ∣ P^2-4*Q ∨ (l:ℤ) ∣ U P Q d) := by
    by_cases h : (l:ℤ) ∣ Q
    · exact ⟨_,cov.1,.inl h⟩
    by_cases e : (l:ℤ) ∣ P^2-4*Q
    · exact ⟨_,cov.1,.inr (.inl e)⟩
    rcases hitsNeighbor pr odd e h with v|v
    · exact ⟨_,cov.1,.inr (.inr v)⟩
    · exact ⟨_,cov.2,.inr (.inr v)⟩
  obtain ⟨d,⟨p,r,pn,ne,po,div⟩,v⟩ := alt
  have mem := (List.mem_cons.mp ((cs p).mpr ⟨Nat.prime_def.mp r,pn⟩)).resolve_left ne
  refine lockSquare hp pr odd qr big po ?_ (by decide)
    (fun j hj => Nat.zero_lt_of_lt ((cs j).mp (by simp [hj])).1.1) mem
  rcases v with h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  right;right
  have pass (i : ℕ) (dv : d ∣ i) : (l:ℤ) ∣ U P Q i := by
    by_cases hd : d=0
    · rw [hd,zero_dvd_iff] at dv; simp [dv,U]
    obtain ⟨a,rfl⟩ := dv
    rw [(powerPair hp (Nat.pos_of_ne_zero hd)).2.1]
    exact dvd_mul_of_dvd_left h _
  exact div.imp (pass _) (pass _)

#print axioms coveredSquare
end Granville
