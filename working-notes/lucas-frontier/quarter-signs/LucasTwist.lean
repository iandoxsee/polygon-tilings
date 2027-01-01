import LucasCube
import LucasDiscriminant
import LucasRank
open LayerPrimitive LucasCube LucasDiscriminant
namespace LucasTwist
variable {P Q : Int} {n q r w : Nat} {s : List Nat}

def Candidate (n r : Nat) := Prime r ∧ r ∣ n ∧ ∀ a, a ∣ n → ¬r ∣ a → a ≤ r+1

theorem distinct (hr : Prime r) (hq : Prime q) (e : r ≠ q) : ¬ r ∣ q :=
  fun h => e ((hq.2 r h).resolve_left (Nat.ne_of_gt hr.1))

theorem ordered (hn : 12 < n) (a : Candidate n r) (b : Candidate n q) (lt : r<q) :
    False := by
  have l := a.2.2 q b.2.1 (distinct a.1 b.1 (by omega))
  have rp := a.1.1
  have hp : r ≤ 2 := by
    by_cases h : r%2=0
    · have u := (a.1.2 2 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)
      omega
    have u := (b.1.2 2 (Nat.dvd_of_mod_eq_zero (by omega))).resolve_left (by decide)
    omega
  obtain ⟨v,hv⟩ := b.2.1
  have clean : ¬q ∣ v := by
    intro u
    have t := a.2.2 (q*q) (by rw [hv];exact Nat.mul_dvd_mul_left _ u)
      (fun h => (a.1.split h).elim (distinct a.1 b.1 (by omega)) (distinct a.1 b.1 (by omega)))
    rw [show q=3 by omega] at t
    omega
  have j := b.2.2 v (by rw [hv];exact Nat.dvd_mul_left _ _) clean
  rw [show q=3 by omega] at hv
  omega

theorem unique (hn : 12 < n) (a : Candidate n r) (b : Candidate n q) : r=q := by
  by_cases l : r<q
  · exact False.elim (ordered hn a b l)
  by_cases u : q<r
  · exact False.elim (ordered hn b a u)
  omega

theorem small {d k : Nat} (dp : 0<d) (e : n=d*k) (bd : d≤r+1)
    (only : ∀ q, Prime q → q ∣ k → q=r) (a : Nat) (ha : a ∣ n) (no : ¬r ∣ a) :
    a ≤ r+1 := by
  have one : a.gcd k = 1 := by
    have ap : 0<a := by
      by_cases z : a=0
      · simp [z] at no
      omega
    have pos := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left a k) ap
    by_cases u : 1<a.gcd k
    · obtain ⟨p,hp,div⟩ := prime_factor u
      have eq := only p hp (Nat.dvd_trans div (Nat.gcd_dvd_right _ _))
      exact False.elim (no (eq ▸ Nat.dvd_trans div (Nat.gcd_dvd_left _ _)))
    omega
  rw [e] at ha
  have z := Nat.dvd_gcd (Nat.dvd_mul_left a d) ha
  rw [Nat.gcd_mul_left,one,Nat.mul_one] at z
  exact Nat.le_trans (Nat.le_of_dvd (by omega) z) bd

theorem restriction (cp : Coprime P Q) (hw : 0<w) (hn : 0<n) (en : n=w*rad s)
    (cs : Complete n s) (nd : s.Nodup) (hr : Prime r) (rn : r ∣ n)
    (o : OddAt r (cube P Q w s)) : Candidate n r := by
  obtain ⟨a,ha,h⟩ := locate hr (odd_divides hr o)
  have pos : 0 < rad s := by
    by_cases z : rad s=0
    · rw [z,Nat.mul_zero] at en; omega
    omega
  have law : ∃ d, 0<d ∧ d≤r+1 ∧ ∀ j, (r:Int) ∣ U P Q j ↔ d ∣ j := by
    by_cases hd : (r:Int) ∣ P^2-4*Q
    · exact ⟨r,by have := hr.1;omega,by omega,ramified hr cp hd⟩
    obtain ⟨d,dp,_,law⟩ := firstLaw hr hd (Nat.mul_pos hw (Nat.pos_of_dvd_of_pos ha pos)) h
    exact ⟨d,dp,LucasRank.rank_bound hr hd dp ((law d).mpr (Nat.dvd_refl _))
      (fun j hj jl z => Nat.not_dvd_of_pos_of_lt hj jl ((law _).mp z)),law⟩
  obtain ⟨d,dp,bd,law⟩ := law
  have dn : d ∣ n := Nat.dvd_trans ((law _).mp h)
    (by rw [en];exact Nat.mul_dvd_mul_left _ ha)
  obtain ⟨k,eq⟩ := dn
  refine ⟨hr,rn,small dp eq bd ?_⟩
  intro q hq qk
  apply Classical.byContradiction
  intro ne
  have qn : q ∣ n := by rw [eq];exact Nat.dvd_mul_left_of_dvd qk _
  have per := List.perm_cons_erase ((cs q).mpr ⟨hq,qn⟩)
  obtain ⟨e,hc⟩ := perm P Q per
  have no := (List.nodup_cons.mp (per.nodup_iff.mp nd)).1
  have pr : ∀ a ∈ s.erase q, Prime a := fun a ha =>
    ((cs a).mp (List.mem_of_mem_erase ha)).1
  rw [hc] at o
  apply not_even hr o
  apply cancel_face hr (consecutive hr cp) hq (distinct hr hq (Ne.symm ne))
    (fun t => no (hit hq pr t)) law
  apply (law _).mpr
  have e1 : n/q=w*rad (s.erase q) := by
    rw [en,e,rad,Nat.mul_comm q,←Nat.mul_assoc,Nat.mul_div_cancel _ (by have := hq.1;omega : 0<q)]
  rw [←e1,Nat.dvd_div_iff_mul_dvd qn, Nat.mul_comm,eq]
  exact Nat.mul_dvd_mul_left _ qk

#print axioms restriction

theorem outside (hw : 0<w) (hn : 0<n) (en : n=w*rad s) (cs : Complete n s)
    (h : HasWitness P Q n) :
    ∃ r, Prime r ∧ ¬r ∣ n ∧ OddAt r (cube P Q w s) := by
  obtain ⟨r,i,hr,hd,first,h1,h2⟩ := h
  have hit : (r:Int) ∣ U P Q n := by
    rw [Int.pow_succ] at h1
    exact Int.dvd_trans (Int.dvd_mul_left _ _) h1
  refine ⟨r,hr,LucasRank.off_index hr hd hn hit first,?_⟩
  obtain ⟨b,eq,unit⟩ := top_only (P:=P) (Q:=Q) hr hw
    (s:=s) (fun a ha => ((cs a).mp ha).1) (by rwa [←en])
  rw [eq,←en]
  exact exact_odd hr (r:=i) ((hr.cancel unit _).mpr (intpow.mpr h1))
    (fun t => h2 (intpow.mp ((hr.cancel unit _).mp t)))

theorem inside (cp : Coprime P Q) (hw : 0<w) (hn : 0<n) (en : n=w*rad s)
    (cs : Complete n s) (nd : s.Nodup) (hr : Prime r) (off : ¬ r ∣ n)
    (o : OddAt r (cube P Q w s)) : HasWitness P Q n := by
  obtain ⟨a,ha,h⟩ := locate hr (odd_divides hr o)
  have pos : 0 < rad s := by
    by_cases z : rad s=0
    · rw [z,Nat.mul_zero] at en; omega
    omega
  have hd := away hr cp (Nat.mul_pos hw (Nat.pos_of_dvd_of_pos ha pos))
    (fun v => off (Nat.dvd_trans v (by rw [en];exact Nat.mul_dvd_mul_left _ ha))) h
  obtain ⟨first,top⟩ := bridge hw hn en cs nd hr hd off o
  obtain ⟨i,h1,h2⟩ := top.exact hr
  exact ⟨r,i,hr,hd,first,intpow.mp h1,fun z => h2 (intpow.mpr z)⟩

theorem twice {x : Nat} (o : OddAt r x) : EvenAt r (r*x) := by
  obtain ⟨i,t,e,ht⟩ := o
  refine ⟨r^i*r,t,?_,ht⟩
  rw [e,Nat.pow_succ, Nat.mul_comm 2 i, Nat.pow_mul,Nat.pow_two]
  ac_rfl

theorem reduce {x : Nat} (hr : Prime r) (hq : Prime q) (ne : r ≠ q)
    (o : OddAt r (q*x)) : OddAt r x := by
  obtain ⟨i,h1,h2⟩ := o.exact hr
  rw [hr.cancel (distinct hr hq ne)] at h1 h2
  exact exact_odd hr h1 h2

def Obstruction (n x : Nat) := Square x ∨ ∃ r, Candidate n r ∧ Square (r*x)

/-- The complete unsigned square or single twist criterion. -/
theorem dichotomy (cp : Coprime P Q) (hw : 0<w) (hn : 12<n) (en : n=w*rad s)
    (cs : Complete n s) (nd : s.Nodup) :
    HasWitness P Q n ↔ ¬ Obstruction n (cube P Q w s) := by
  have pos : 0<n := by omega
  constructor
  · intro h v
    obtain ⟨r,hr,off,o⟩ := outside hw pos en cs h
    rcases v with a|⟨q,hq,b⟩
    · exact odd_nonsquare hr o a
    have no : ¬r ∣ q := fun d => off (Nat.dvd_trans d hq.2.1)
    obtain ⟨i,h1,h2⟩ := o.exact hr
    exact odd_nonsquare hr (exact_odd hr (r:=i) ((hr.cancel no _).mpr h1)
      (fun t => h2 ((hr.cancel no _).mp t))) b
  intro no
  obtain ⟨r,hr,o⟩ := nonsquare_odd (fun sq => no (Or.inl sq))
  by_cases rn : r ∣ n
  · have a := restriction cp hw pos en cs nd hr rn o
    obtain ⟨q,hq,u⟩ := nonsquare_odd (n:=r*cube P Q w s)
      (fun sq => no (Or.inr ⟨r,a,sq⟩))
    have ne : q≠r := by
      intro h
      subst q
      exact not_even hr u (twice o)
    have v := reduce hq hr ne u
    exact inside cp hw pos en cs nd hq
      (fun d => ne (unique hn (restriction cp hw pos en cs nd hq d v) a)) v
  exact inside cp hw pos en cs nd hr rn o

#print axioms unique
#print axioms dichotomy
end LucasTwist
