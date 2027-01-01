import NeighborPowers
import LucasLift
namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m l q p w d : ℕ} {s : List ℕ}

def Crossed (p q d : ℕ) : Prop :=
  0 < d ∧ ∃ k h u : ℕ, k+h=2*u ∧ ((q = p+k*d ∧ p*q=1+h*d) ∨ (q+p=k*d ∧ p*q+1=h*d))

private theorem shiftAtZero (zero : (U P Q d:ZMod l) = 0) (a k : ℕ) :
    (U P Q (a+k*d):ZMod l) = (U P Q a:ZMod l)*(U P Q (d+1):ZMod l)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc, LucasLift.step]
    rw [Int.cast_add,Int.cast_mul,Int.cast_mul,zero,zero_mul,add_zero,ih,pow_succ,mul_assoc]


private lemma backwardIdentity (a j : ℕ) :
    U P Q (a+j) * U P Q (j+1) - U P Q (a+j+1)* U P Q j = U P Q a * Q^j := by
  rw [LucasLift.step a j,show a+j+1=a+(j+1) by omega,LucasLift.step a (j+1)]
  linear_combination U P Q a * cassiniShift P Q j

private lemma backwardShift (zero : (U P Q d:ZMod l) = 0) {a j k : ℕ}
    (e : a+j=k*d) :
    (U P Q a:ZMod l)*(Q:ZMod l)^j = -(U P Q j:ZMod l)*(U P Q (d+1):ZMod l)^k := by
  have h := congrArg (fun x : ℤ => (x:ZMod l)) (backwardIdentity (P:=P) (Q:=Q) a j)
  rw [e, Nat.add_comm (k*d) 1] at h
  have z := shiftAtZero zero 0 k
  rw [zero_add,U,Int.cast_zero,zero_mul] at z
  rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_pow,z,
      zero_mul,zero_sub,shiftAtZero zero 1 k,U,Int.cast_one,one_mul] at h
  rw [← h]
  ring

private theorem reversePair [Fact l.Prime] (hp : Admissible P Q)
    (zero : (U P Q d:ZMod l) = 0) (qn : (Q:ZMod l) ≠ 0)
    (po : p%2=1) {k h u : ℕ} (a : q+p=k*d) (b : p*q+1=h*d) (c : k+h=2*u) :
    ∃ z : ZMod l, (U P Q q:ZMod l) * (U (V P Q p) (Q^p) q:ZMod l) = z^2 := by
  have f := backwardShift zero a
  have g := backwardShift zero b
  rw [(powerPair hp (by omega : 0<p)).2.1,Int.cast_mul,U,Int.cast_one,neg_mul,one_mul,pow_one] at g
  refine ⟨(U P Q (d+1):ZMod l)^u/(Q:ZMod l)^((p+1)/2),?_⟩
  rw [div_pow,eq_div_iff (pow_ne_zero _ (pow_ne_zero _ qn)),← pow_mul,
    show (p+1)/2*2=p+1 by omega,pow_succ,mul_mul_mul_comm,f]
  rw [←pow_mul,mul_comm u,←c,pow_add]
  linear_combination -((U P Q (d+1):ZMod l)^k) * g

theorem crossedPair (hp : Admissible P Q) (pr : Nat.Prime l)
    (qr : Nat.Prime q) (big : l+1<q)
    (zero : (l:ℤ) ∣ U P Q d) (po : p%2=1) (cr : Crossed p q d) :
    ∃ z : ZMod l, (U P Q q:ZMod l) * (U (V P Q p) (Q^p) q:ZMod l) = z^2 := by
  let _ : Fact l.Prime := ⟨pr⟩
  obtain ⟨_,k,h,u,c,cases⟩ := cr
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr zero
  rcases cases with ⟨a,b⟩|⟨a,b⟩
  case inr =>
    by_cases tq : (l:ℤ) ∣ Q
    · have := pr.two_le
      exact lockedPair hp qr (by omega) po (.inl tq)
    exact reversePair hp z (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp tq) po a b c
  have f := shiftAtZero z p k
  have g := shiftAtZero z 1 h
  rw [←a] at f
  rw [←b,(powerPair hp (by omega : 0<p)).2.1,Int.cast_mul,U,Int.cast_one,one_mul] at g
  refine ⟨(U P Q (d+1):ZMod l)^u,?_⟩
  rw [f,mul_right_comm,g,←pow_add,add_comm h k,c,mul_comm 2 u,pow_mul]

private lemma swapPair (hp : Admissible P Q) (pr : Nat.Prime l) (odd : 2 < l)
    (qr : Nat.Prime q) (big : l+1<q)
    (pp : Nat.Prime p) (gt : l+1<p) (lock : Locked P Q l q) :
    ∃ z : ZMod l, (U P Q q:ZMod l) * (U (V P Q p) (Q^p) q:ZMod l) = z^2 := by
  let _ : Fact l.Prime := ⟨pr⟩
  obtain ⟨z,h⟩ := lockedPair hp pp (by omega) (Nat.odd_iff.mp (qr.odd_of_ne_two (by omega))) lock
  have u := axisUnit hp pr odd pp gt
  have e := (powerPair hp pp.pos).2.1 q
  rw [mul_comm,(powerPair hp qr.pos).2.1] at e
  have f := congrArg (fun x : ℤ => (x:ZMod l)) e.symm
  rw [Int.cast_mul,Int.cast_mul] at f
  refine ⟨(U P Q q:ZMod l)*z/(U P Q p:ZMod l),?_⟩
  rw [div_pow,eq_div_iff (pow_ne_zero _ u),mul_pow,←h]
  linear_combination (U P Q q:ZMod l)*(U P Q p:ZMod l)*f

def CrossLock (P Q : ℤ) (l p q : ℕ) : Prop :=
  Locked P Q l p ∨ (∃ d, (l:ℤ) ∣ U P Q d ∧ Crossed p q d) ∨
    (Nat.Prime p ∧ l+1<p ∧ Locked P Q l q)

/-- At an early zero, transfer an entire pair by composition. -/
private lemma sampleCrossed (hp : Admissible P Q) (pr : Nat.Prime l) (odd : 2<l)
    (qr : Nat.Prime q) (big : l+1<q) (hw : 0<w)
    (po : p%2=1) (lock : CrossLock P Q l p q) :
    ∃ z : ZMod l, (U (V P Q w) (Q^w) q:ZMod l) *
      (U (V (V P Q w) (Q^w) p) ((Q^w)^p) q:ZMod l) = z^2 := by
  have ap := (powerPair hp hw).1
  have hl := pr.two_le
  rcases lock with standard|⟨d,zero,cr⟩|⟨pp,gt,v⟩
  case inr.inr => exact swapPair ap pr odd qr big pp gt (sampleLocked hp hw pr v)
  · exact lockedPair ap qr (by omega) po (sampleLocked hp hw pr standard)
  by_cases v : (l:ℤ) ∣ U P Q w
  · refine lockedPair ap qr (by omega) po (.inr (.inl ?_))
    rw [(powerPair hp hw).2.2]
    exact dvd_mul_of_dvd_right (dvd_pow v (by decide : 2 ≠ 0)) _
  have e := (powerPair hp cr.1).2.1 w
  rw [mul_comm d,(powerPair hp hw).2.1] at e
  have t := dvd_mul_of_dvd_left zero (U (V P Q d) (Q^d) w)
  rw [← e] at t
  exact crossedPair ap pr qr big ((LayerPrimitive.Prime.zsplit (Nat.prime_def.mp pr) t).resolve_left v) po cr

private lemma crossAcross (hp : Admissible P Q) (pr : Nat.Prime l) (odd : 2 < l)
    (qr : Nat.Prime q) (big : l+1 < q) (po : p%2=1) (lock : CrossLock P Q l p q)
    (hw : 0<w) (pos : ∀ j ∈ s, 0<j) :
    UnitSquare ((face P Q q w s:ZMod l) * (face P Q q (w*p) s:ZMod l)) := by
  let _ : Fact l.Prime := ⟨pr⟩
  induction s generalizing w with
  | nil =>
    have pp : 0<p := by omega
    have hw' := (powerPair hp hw).1
    rw [face,face,Vmul hp hw pp,pow_mul]
    obtain ⟨z,e⟩ := sampleCrossed hp pr odd qr big hw po lock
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

theorem crossLockSquare (hp : Admissible P Q) (pr : Nat.Prime l) (odd : 2 < l)
    (qr : Nat.Prime q) (big : l+1 < q) (po : p%2=1) (lock : CrossLock P Q l p q)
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
      exact crossAcross hp pr odd qr big po lock hw ps
    exact (ih hw ps m).mul (ih (Nat.mul_pos hw (pos j (by simp))) ps m)

/-- A different prime may be chosen on each side. -/
def CrossAt (n q l d : ℕ) : Prop :=
  ∃ p, Nat.Prime p ∧ p ∣ n ∧ p ≠ q ∧ p%2=1 ∧ ((d ∣ p-1 ∨ d ∣ p+1) ∨ Crossed p q d ∨ (l+1<p ∧ (d ∣ q-1 ∨ d ∣ q+1)))

def CrossCovered (n q l : ℕ) := CrossAt n q l (l-1) ∧ CrossAt n q l (l+1)

theorem crossSquare (hp : Admissible P Q) (pr : Nat.Prime l) (odd : 2 < l)
    (qr : Nat.Prime q) (big : l+1 < q) (cs : Complete n (q::s))
    (cov : CrossCovered n q l) : UnitSquare (face P Q q 1 s:ZMod l) := by
  have alt : ∃ d, CrossAt n q l d ∧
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
  refine crossLockSquare hp pr odd qr big po ?_ (by decide)
    (fun j hj => Nat.zero_lt_of_lt ((cs j).mp (by simp [hj])).1.1) mem
  rcases v with h|h|h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  have pass (i : ℕ) (dv : d ∣ i) : (l:ℤ) ∣ U P Q i := by
    by_cases hd : d=0
    · rw [hd,zero_dvd_iff] at dv; simp [dv,U]
    obtain ⟨a,rfl⟩ := dv
    rw [(powerPair hp (Nat.pos_of_ne_zero hd)).2.1]
    exact dvd_mul_of_dvd_left h _
  rcases div with div|cr|⟨gt,div⟩
  · exact .inl (.inr (.inr (div.imp (pass _) (pass _))))
  · exact .inr (.inl ⟨_,h,cr⟩)
  · exact .inr (.inr ⟨r,gt,.inr (.inr (div.imp (pass _) (pass _)))⟩)


#print axioms crossedPair
#print axioms crossSquare
theorem crossReturn (hp : Admissible P Q) (hn : 12 < n) (sf : Squarefree n)
    (ret : ReturnAt P Q n q) (pr : Nat.Prime l) (odd : 2<l) (big : l+1<q)
    (cov : CrossCovered n q l) (bad : ¬ HasWitness P Q n) :
    ∃ z : ZMod l, (oriented q:ZMod l) = z^2 := by
  let _ : Fact l.Prime := ⟨pr⟩
  obtain ⟨a,ea,ca,na⟩ := squarefreeList sf (by omega : 0<n)
  have qr := Nat.prime_def.mpr ret.1.1
  have b := ret.2.1
  have per := List.perm_cons_erase ((ca q).mpr ⟨ret.1.1,ret.1.2.1⟩)
  let s := a.erase q
  have cs : Complete n (q::s) := fun j => per.mem_iff.symm.trans (ca j)
  have en : n=1*LucasCube.rad (q::s) :=
    ea.trans (congrArg (1*·) (LucasCube.perm P Q per).1)
  obtain ⟨z,e⟩ := (oneSquare hp hn sf qr b en cs (per.nodup_iff.mp na)
    (t:=q) (.inr (.inl ret))).mp bad
  have c3 : Covered n q 3 := by
    obtain ⟨p,r,pn,ne,po,_⟩ := cov.1
    exact ⟨⟨p,r,pn,ne,po,.inl (by omega)⟩,⟨p,r,pn,ne,po,by omega⟩⟩
  obtain ⟨y,ny,hy⟩ := coveredSquare hp Nat.prime_three (by decide) qr (by omega) cs c3
  have one : (face P Q q 1 s:ZMod 3) = 1 := by
    rw [hy]
    exact (by decide : ∀ u : ZMod 3, u ≠ 0 → u^2=1) y ny
  have eq : oriented q * face P Q q 1 s = z^2 := by
    have rq : (q:ZMod 3)=1 ↔ q%3=1 := by
      rw [← Nat.cast_one (R:=ZMod 3),ZMod.natCast_eq_natCast_iff]; rfl
    unfold orient3 at e
    simp only [Int.cast_mul,Int.cast_natCast,one,mul_one,rq] at e
    unfold oriented
    split <;> rename_i h <;> simp [h] at e ⊢ <;> exact e
  obtain ⟨u,nu,hu⟩ := crossSquare hp pr odd qr big cs cov
  have t := congrArg (fun x : ℤ => (x:ZMod l)) eq
  rw [Int.cast_mul,hu,Int.cast_pow] at t
  exact ⟨(z:ZMod l)/u,by rw [div_pow,eq_div_iff (pow_ne_zero _ nu),t]⟩

theorem crossWitness (hp : Admissible P Q) (hn : 12 < n) (sf : Squarefree n)
    (ret : ReturnAt P Q n q) (pr : Nat.Prime l) (odd : 2<l) (big : l+1<q)
    (cov : CrossCovered n q l) (nonsq : ¬∃ z : ZMod l, (oriented q:ZMod l) = z^2) :
    HasWitness P Q n := by
  by_contra bad
  exact nonsq (crossReturn hp hn sf ret pr odd big cov bad)

#print axioms crossReturn
#print axioms crossWitness

/-- H=b*m is the rank, m its squarefree support. Check one cover to
    obtain the whole ray H*q^(a+1), allowing repetitions in H as well. -/
theorem crossPowers {b : ℕ} (hp : Admissible P Q) (bp : 0<b)
    (supp : ∀ r, Nat.Prime r → r ∣ b → r ∣ m)
    (qr : Nat.Prime q) (gt : 1<m) (hn : 12<m*q) (sf : Squarefree (m*q))
    (off : ¬ (q:ℤ) ∣ P^2-4*Q) (law : ∀ j, (q:ℤ) ∣ U P Q j ↔ b*m ∣ j)
    (pr : Nat.Prime l) (odd : 2<l) (big : l+1<q)
    (cov : CrossCovered (m*q) q l) (nonsq : ¬∃ z : ZMod l, (oriented q:ZMod l) = z^2)
    (a : ℕ) : HasWitness P Q (b*m*q^(a+1)) := by
  let t := b*q^a
  have tp : 0<t := Nat.mul_pos bp (pow_pos qr.pos _)
  have cop := (Nat.squarefree_mul_iff.mp sf).1.pow_right a
  have red (j : ℕ) : (q:ℤ) ∣ U P Q (t*j) ↔ m ∣ j := by
    rw [law,show t*j=b*(q^a*j) by unfold t; ring,mul_dvd_mul_iff_left bp.ne']
    exact ⟨cop.dvd_of_dvd_mul_left, fun d => dvd_mul_of_dvd_right d _⟩
  have unit : ¬(q:ℤ) ∣ U P Q t := by
    simpa [Nat.dvd_one,show m ≠ 1 by omega] using (red 1).not
  have qp : LayerPrimitive.Prime q := Nat.prime_def.mp qr
  obtain ⟨ap,mul,disc⟩ := powerPair hp tp
  have rl (j : ℕ) : (q:ℤ) ∣ U (V P Q t) (Q^t) j ↔ m ∣ j := by
    rw [←red,mul]
    exact ⟨fun d => dvd_mul_of_dvd_right d _,fun d => (qp.zsplit d).resolve_left unit⟩
  have of' : ¬(q:ℤ) ∣ V P Q t ^ 2 - 4*Q^t := by
    rw [disc,sq (U P Q t)]
    exact fun d => (qp.zsplit ((qp.zsplit d).resolve_left off)).elim unit unit
  have h := rankNeighbor (by omega) qr (by omega) of' rl
  have bd : m ≤ q+1 := h.elim
    (fun d => (Nat.le_of_dvd (by omega) d).trans (by omega)) (Nat.le_of_dvd (by omega))
  have ret : ReturnAt (V P Q t) (Q^t) (m*q) q :=
    ⟨⟨qp,dvd_mul_left _ _,LucasTwist.small (by omega : 0<m) rfl bd
       (fun r hr d => (Nat.prime_dvd_prime_iff_eq (Nat.prime_def.mpr hr) qr).mp d)⟩,
      by omega,m,gt,rfl,of',rl,h⟩
  have st : ∀ r, Nat.Prime r → r ∣ t → r ∣ m*q := by
    intro r rp d
    rcases rp.dvd_mul.mp d with y|y
    · exact dvd_mul_of_dvd_left (supp r rp y) _
    · exact dvd_mul_of_dvd_right (rp.dvd_of_dvd_pow y) _
  rw [show b*m*q^(a+1)=t*(m*q) by unfold t; rw [pow_succ];ring,
    powerOdd hp tp (by omega) st]
  exact crossWitness ap hn sf ret pr odd big cov nonsq

#print axioms crossPowers
private lemma mod24case (a : ℕ) (ha : 12<a) (ao : a%2=1) (at3 : a%3 ≠ 0)
    (na : ¬(12 ∣ a-1 ∨ 12 ∣ a+1)) : a%24=5 ∨ a%24=7 ∨ a%24=17 ∨ a%24=19 := by
  have t := Nat.mod_mod_of_dvd a (by decide : 2 ∣ 24)
  have v := Nat.mod_mod_of_dvd a (by decide : 3 ∣ 24)
  have u := Nat.mod_mod_of_dvd a (by decide : 12 ∣ 24)
  have g : a%12 ≠ 1 ∧ a%12 ≠ 11 := by omega
  rw [←t] at ao
  rw [←v] at at3
  rw [←u] at g
  have b : a%24 < 24 := Nat.mod_lt a (by decide)
  generalize a%24=x at ao at3 g b ⊢
  interval_cases x <;> omega

/-- The new alternative completes the modulus-twelve side at eleven. -/
theorem crossEleven (pp : Nat.Prime p) (qr : Nat.Prime q) (hp : 12 < p) (hq : p<q)
    (pn : p ∣ n) (res : q%5=1 ∨ q%5=4) : CrossCovered n q 11 := by
  have po := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have qo := Nat.odd_iff.mp (qr.odd_of_ne_two (by omega))
  have pt := (largePrime pp (by omega)).2.1
  have qt := (largePrime qr (by omega)).2.1
  refine ⟨⟨p,pp,pn,hq.ne,po,.inr (.inr ⟨hp,?_⟩)⟩,⟨p,pp,pn,hq.ne,po,?_⟩⟩
  · change 10 ∣ q-1 ∨ 10 ∣ q+1
    omega
  change (12 ∣ p-1 ∨ 12 ∣ p+1) ∨ Crossed p q 12 ∨ (12<p ∧ (12 ∣ q-1 ∨ 12 ∣ q+1))
  by_cases a : 12 ∣ p-1 ∨ 12 ∣ p+1
  · exact .inl a
  by_cases b : 12 ∣ q-1 ∨ 12 ∣ q+1
  · exact .inr (.inr ⟨hp,b⟩)
  have pp' : p%24=5 ∨ p%24=7 ∨ p%24=17 ∨ p%24=19 := mod24case p hp po pt a
  have qq' : q%24=5 ∨ q%24=7 ∨ q%24=17 ∨ q%24=19 := mod24case q (by omega) qo qt b
  refine .inr (.inl ⟨by decide,?_⟩)
  have tab := Nat.mul_mod p q 24
  rcases pp' with hp'|hp'|hp'|hp' <;> rcases qq' with hq'|hq'|hq'|hq' <;>
    rw [hp',hq'] at tab <;>
    first
    | exact ⟨(q-p)/12,(p*q-1)/12,(q-p+p*q-1)/24, by omega, .inl ⟨by omega,by omega⟩⟩
    | exact ⟨(q+p)/12,(p*q+1)/12,(q+p+p*q+1)/24, by omega, .inr ⟨by omega,by omega⟩⟩

#print axioms crossEleven
end Granville

