import LucasTwist
import MersennePair
open LayerPrimitive LucasCube LucasTwist MersennePair LucasDiscriminant
namespace BothSigns
variable {P Q : Int} {p q w : Nat}

theorem same (hp : P%257=3) (hq : Q%257=2) (j : Nat) :
    U P Q j % 257 = (M j : Int)%257 := by
  rw [← formula]
  match j with
  | 0 => rfl
  | 1 => rfl
  | j+2 =>
    have a := same hp hq j
    have b := same hp hq (j+1)
    rw [← formula] at a b
    rw [recU,recU,Int.sub_emod,Int.mul_emod,Int.mul_emod Q,hp,hq,a,b,
        Int.sub_emod (3*_),Int.mul_emod (3:Int) (U 3 2 (j+1)),Int.mul_emod (2:Int) (U 3 2 j)]
    rfl

theorem cmul {a b c d : Int} (u : a%257=b%257) (v : c%257=d%257) :
    (a*c)%257=(b*d)%257 := by
  rw [Int.mul_emod,u,v,← Int.mul_emod]

theorem absolute {x : Int} {m : Nat} (eq : x%257=(m:Int)%257)
    (h : Sq x.natAbs) : Sq m := by
  obtain ⟨s,hs⟩ := h
  rcases Int.natAbs_eq x with v|v
  · exact ⟨s,by omega⟩
  refine ⟨16*s,?_⟩
  rw [show 16*s*(16*s)=256*(s*s) by grind,Nat.mul_mod,←hs,←Nat.mul_mod]
  omega

theorem unsquare (hp : P%257=3) (hq : Q%257=2)
    (hw : w%2=1) (gp : Good p) (gq : Good q) :
    ¬Sq (cube P Q w [p,q]) := by
  intro h
  have a := cmul (cmul (same hp hq w) (same hp hq (w*p)))
    (cmul (same hp hq (w*q)) (same hp hq (w*p*q)))
  rw [←Int.natCast_mul,←Int.natCast_mul,←Int.natCast_mul,←Nat.mul_assoc] at a
  apply nonsq hw gp gq
  apply absolute a
  simp only [Int.natAbs_mul]
  simp only [cube] at h
  rwa [show (U P Q w).natAbs*(U P Q (w*p)).natAbs*
      ((U P Q (w*q)).natAbs*(U P Q (w*p*q)).natAbs) =
      (U P Q w).natAbs*(U P Q (w*q)).natAbs*
      ((U P Q (w*p)).natAbs*(U P Q (w*p*q)).natAbs) by ac_rfl]

theorem untwist {q x : Nat} (h : ∃ t : Nat, q*(t*t)%257=1)
    (sq : Square (q*x)) : Sq x := by
  obtain ⟨t,v⟩ := h
  obtain ⟨a,eq⟩ := sq
  refine ⟨a*t,?_⟩
  rw [show a*t*(a*t)=a*a*(t*t) by ac_rfl,←eq,
    show q*x*(t*t)=x*(q*(t*t)) by ac_rfl,Nat.mul_mod x,v,Nat.mul_one,Nat.mod_mod]

theorem criterion (cp : Coprime P Q) (hp : P%257=3) (hq : Q%257=2)
    (pp : Prime p) (pq : Prime q) (lt : p<q)
    (gp : Good p) (gq : Good q) (sq : ∃ t : Nat, q*(t*t)%257=1)
    (i j : Nat) : HasWitness P Q (p^(i+1)*q^(j+1)) := by
  let w := p^i*q^j
  let n := p^(i+1)*q^(j+1)
  have pe := pp.1
  have qe := pq.1
  have gap : p+1<q := by unfold Good at *;omega
  have a : p%2=1 := by unfold Good at gp;omega
  have b : q%2=1 := by unfold Good at gq;omega
  have odd : w%2=1 := by
    unfold w
    rw [Nat.mul_mod,Nat.pow_mod p,Nat.pow_mod q,a,b,Nat.one_pow,Nat.one_pow]
  have eq : n=w*rad [p,q] := by
    simp only [n,w,rad,Nat.pow_succ,Nat.mul_one]; ac_rfl
  have pos : 12<n := by
    have h : 15 ≤ p*q := Nat.mul_le_mul (by omega : 3≤p) (by omega : 5≤q)
    rw [eq,rad,rad,rad,Nat.mul_one]
    have := Nat.mul_le_mul_right (p*q) (by omega : 1≤w)
    omega
  have pd : p ∣ n := by rw [eq,rad];exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
  have qd : q ∣ n := by
    rw [eq,rad,rad,rad,Nat.mul_one]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left _ _) _
  have cs : Complete n [p,q] := by
    intro t
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨pp,pd⟩
      exact ⟨pq,qd⟩
    rintro ⟨pt,d⟩
    rcases pt.split d with e|e
    · exact Or.inl (Classical.byContradiction (fun z =>
        pt.powfree (distinct pt pp z) (i+1) e))
    exact Or.inr (Classical.byContradiction (fun z =>
      pt.powfree (distinct pt pq z) (j+1) e))
  apply (dichotomy cp (by omega) pos eq cs (by simp [show p≠q by omega])).mpr
  have no := unsquare hp hq odd gp gq
  rintro (⟨a,h⟩|⟨r,cr,hs⟩)
  · exact no ⟨a,by rw [h]⟩
  have v := (cs r).mpr ⟨cr.1,cr.2.1⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v
  rcases v with e|e
  · subst r
    have := cr.2.2 q qd (distinct pp pq (by omega))
    omega
  subst r
  exact no (untwist sq hs)

theorem ray (k i j : Nat) :
    HasWitness 3 (2+771*(k:Int)) (3^(i+1)*11^(j+1)) := by
  have cp : Coprime 3 (2+771*(k:Int)) := by
    intro r hr d
    have t := cast_dvd.mpr d
    change r ∣ 3 at t
    have := Nat.le_of_dvd (by decide : 0<3) t
    have := hr.1
    have u : r=3 := by
      by_cases h : r = 2
      · rw [h] at t; contradiction
      omega
    subst r
    omega
  have three : Prime 3 := by
    refine ⟨by decide,fun x hx => ?_⟩
    have h := Nat.le_of_dvd (by decide : 0<3) hx
    have := Nat.pos_of_dvd_of_pos hx (by decide)
    by_cases e : x=2
    · subst x; contradiction
    omega
  have eleven : Prime 11 := (primeTest_iff 11).mp (by decide)
  exact criterion cp (by decide) (by omega) three eleven (by decide)
    (by decide) (by decide) ⟨50,by decide⟩ i j

#print axioms ray
#print axioms criterion
end BothSigns
