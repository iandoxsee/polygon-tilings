import LucasLift
open LayerPrimitive
namespace LucasCube
variable {P Q : Int} {s t : List Nat} {w n q r : Nat}

def rad : List Nat → Nat
  | [] => 1
  | a::l => a*rad l

def cube (P Q : Int) (w : Nat) : List Nat → Nat
  | [] => (U P Q w).natAbs
  | a::l => cube P Q w l * cube P Q (w*a) l

theorem perm (P Q : Int) (h : s.Perm t) :
    rad s = rad t ∧ ∀ w, cube P Q w s = cube P Q w t := by
  induction h with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons x _ ih => exact ⟨by simp only [rad,ih.1], fun w => by simp only [cube,ih.2]⟩
  | swap a b l =>
    constructor
    · simp only [rad]; ac_rfl
    intro x
    simp only [cube,Nat.mul_right_comm x a b]
    ac_rfl
  | trans _ _ ih j => exact ⟨ih.1.trans j.1, fun w => (ih.2 w).trans (j.2 w)⟩

theorem hit (hq : Prime q) (pr : ∀ a ∈ s, Prime a)
    (h : q ∣ rad s) : q ∈ s := by
  induction s with
  | nil => exact False.elim (Nat.ne_of_gt hq.1 (Nat.eq_one_of_dvd_one h))
  | cons a s ih =>
    rcases hq.split h with d|d
    · exact List.mem_cons.mpr (Or.inl (((pr a (by simp)).2 _ d).resolve_left
        (Nat.ne_of_gt hq.1)))
    exact List.mem_cons.mpr (Or.inr (ih (fun b hb => pr b (by simp [hb])) d))

def EvenAt (r a : Nat) := ∃ b u : Nat, a=b*b*u ∧ ¬r ∣ u

theorem mulEven (hr : Prime r) {x y : Nat} (a : EvenAt r x) (b : EvenAt r y) :
    EvenAt r (x*y) := by
  obtain ⟨l,u,rfl,hu⟩ := a
  obtain ⟨m,v,rfl,hv⟩ := b
  exact ⟨l*m,u*v,by ac_rfl,fun d => (hr.split d).elim hu hv⟩

theorem paired (hr : Prime r) (hd : ∀ i, (r:Int) ∣ U P Q i → ¬(r:Int) ∣ U P Q (i+1)) (nr : ¬ r ∣ q)
    (h : ∀ a, a ∣ rad s → (r:Int) ∣ U P Q (w*a*q) → (r:Int) ∣ U P Q (w*a)) :
    EvenAt r (cube P Q w s * cube P Q (w*q) s) := by
  induction s generalizing w with
  | nil =>
    simp only [cube]
    by_cases t : (r:Int) ∣ U P Q w
    · obtain ⟨l,e,no⟩ := LucasLift.lift hr hd t nr
      exact ⟨_,l,by rw [e,←Nat.mul_assoc],no⟩
    specialize h 1 (Nat.dvd_refl _)
    rw [Nat.mul_one] at h
    exact ⟨1,_,by simp,fun d => (hr.split d).elim (fun z => t (cast_dvd.mp z))
      (fun z => t (h (cast_dvd.mp z)))⟩
  | cons a s ih =>
    simp only [cube]
    rw [Nat.mul_right_comm w q a,
        show ∀ x y z v : Nat, x*y*(z*v)=x*z*(y*v) from fun _ _ _ _ => by ac_rfl]
    apply mulEven hr
    · exact ih fun x dx => h _ (Nat.dvd_mul_left_of_dvd dx a)
    apply ih
    intro x dx
    rw [Nat.mul_assoc w]
    exact h (a*x) (Nat.mul_dvd_mul_left a dx)

theorem cancel_face (hr : Prime r) (hd : ∀ i, (r:Int) ∣ U P Q i → ¬(r:Int) ∣ U P Q (i+1)) (hq : Prime q)
    (nr : ¬ r ∣ q) (nq : ¬ q ∣ rad s) {d : Nat} (law : ∀ j, (r:Int) ∣ U P Q j ↔ d ∣ j)
    (old : (r:Int) ∣ U P Q (w*rad s)) :
    EvenAt r (cube P Q w (q::s)) := by
  apply paired hr hd nr
  intro a ha h
  obtain ⟨b,hb⟩ := ha
  have eq : q.gcd b=1 := by
    rcases hq.2 _ (Nat.gcd_dvd_left q b) with e | e
    · exact e
    have z := Nat.gcd_dvd_right q b
    rw [e] at z
    exact False.elim (nq (by rw [hb];exact Nat.dvd_mul_left_of_dvd z a))
  have l := (law _).mp old
  rw [hb,←Nat.mul_assoc] at l
  have u := Nat.dvd_gcd ((law _).mp h) l
  rw [Nat.gcd_mul_left,eq,Nat.mul_one] at u
  exact (law _).mpr u

theorem odd_divides (hr : Prime r) {v : Nat} (h : OddAt r v) : r ∣ v := by
  obtain ⟨i,h1,_⟩ := h.exact hr
  rw [Nat.pow_succ] at h1
  exact Nat.dvd_trans (Nat.dvd_mul_left _ _) h1

theorem not_even (hr : Prime r) {v : Nat} (o : OddAt r v) (e : EvenAt r v) : False := by
  obtain ⟨a,u,rfl,hu⟩ := e
  obtain ⟨i,g,j⟩ := o.exact hr
  rw [Nat.mul_comm _ u,hr.cancel hu] at g j
  exact odd_nonsquare hr (exact_odd hr g j) ⟨a,rfl⟩

theorem locate (hr : Prime r) (h : r ∣ cube P Q w s) :
    ∃ a, a ∣ rad s ∧ (r:Int) ∣ U P Q (w*a) := by
  induction s generalizing w with
  | nil => exact ⟨1,Nat.dvd_refl 1,by rw [Nat.mul_one];exact cast_dvd.mp h⟩
  | cons q s ih =>
    rcases hr.split h with t|t
    · obtain ⟨a,ha,d⟩ := ih t
      exact ⟨a,Nat.dvd_mul_left_of_dvd ha _,d⟩
    obtain ⟨a,ha,d⟩ := ih t
    exact ⟨q*a,Nat.mul_dvd_mul_left _ ha,by rwa [←Nat.mul_assoc]⟩

theorem top_only (hr : Prime r) (hw : 0 < w) (pr : ∀ a ∈ s, Prime a)
    (first : ∀ j, 0 < j → j < w*rad s → ¬(r:Int) ∣ U P Q j) :
    ∃ b, cube P Q w s = b * (U P Q (w*rad s)).natAbs ∧ ¬ r ∣ b := by
  induction s generalizing w with
  | nil => exact ⟨1,by simp [rad,cube],fun d => Nat.ne_of_gt hr.1 (Nat.eq_one_of_dvd_one d)⟩
  | cons q s ih =>
    have gt := (pr q (by simp)).1
    simp only [rad,←Nat.mul_assoc] at first ⊢
    obtain ⟨b,eq,hb⟩ := ih (Nat.mul_pos hw (by omega : 0 < q))
      (fun a ha => pr a (by simp [ha])) first
    refine ⟨cube P Q w s*b, by rw [cube,eq,←Nat.mul_assoc], ?_⟩
    intro d
    obtain ⟨a,ha,h⟩ := locate hr ((hr.split d).resolve_right hb)
    have pos : 0 < rad s := by
      have gen (l : List Nat) (p : ∀ a ∈ l, Prime a) : 0 < rad l := by
        induction l with
        | nil => exact Nat.zero_lt_one
        | cons x l hi =>
          have := (p x (by simp)).1
          exact Nat.mul_pos (by omega : 0<x) (hi (fun y hy => p y (by simp [hy])))
      exact gen s (fun x hx => pr x (by simp [hx]))
    apply first _ (Nat.mul_pos hw (Nat.pos_of_dvd_of_pos ha pos)) _ h
    have v := Nat.mul_le_mul_left w (Nat.le_of_dvd pos ha)
    rw [Nat.mul_right_comm w q]
    exact Nat.lt_of_le_of_lt v (by simpa using Nat.mul_lt_mul_of_pos_left gt (Nat.mul_pos hw pos))

theorem bridge (hw : 0 < w) (hn : 0<n) (en : n=w*rad s)
    (cs : Complete n s) (nd : s.Nodup)
    (hr : Prime r) (hd : ¬(r:Int) ∣ P^2-4*Q) (off : ¬r ∣ n)
    (o : OddAt r (cube P Q w s)) :
    (∀ j, 0 < j → j < n → ¬(r:Int) ∣ U P Q j) ∧ OddAt r (U P Q n).natAbs := by
  obtain ⟨a,ha,h⟩ := locate hr (odd_divides hr o)
  have pos : 0 < rad s := by
    by_cases z : rad s = 0
    · rw [z,Nat.mul_zero] at en; omega
    omega
  obtain ⟨d,_,_,law⟩ := firstLaw hr hd (Nat.mul_pos hw (Nat.pos_of_dvd_of_pos ha pos)) h
  have top : (r:Int) ∣ U P Q n := (law _).mpr
    (Nat.dvd_trans ((law _).mp h) (by rw [en];exact Nat.mul_dvd_mul_left _ ha))
  have first : ∀ j, 0 < j → j < n → ¬(r:Int) ∣ U P Q j := by
    apply (maximal hn hr hd top).mpr
    intro q hq qn old
    have per := List.perm_cons_erase ((cs q).mpr ⟨hq,qn⟩)
    obtain ⟨e,hc⟩ := perm P Q per
    have no := (List.nodup_cons.mp (per.nodup_iff.mp nd)).1
    have pr : ∀ a ∈ s.erase q, Prime a := fun a ha =>
      ((cs a).mp (List.mem_of_mem_erase ha)).1
    rw [hc] at o
    rw [en,e,rad, Nat.mul_comm q,←Nat.mul_assoc,Nat.mul_div_cancel _ (by have := hq.1;omega : 0<q)] at old
    apply not_even hr o
    apply cancel_face hr (adj hr hd) hq (fun t => off (Nat.dvd_trans t qn)) (fun t => no (hit hq pr t)) law old
  refine ⟨first,?_⟩
  obtain ⟨b,eq,unit⟩ := top_only (P:=P) (Q:=Q) hr hw
    (s:=s) (fun a ha => ((cs a).mp ha).1) (by rwa [←en])
  obtain ⟨i,h1,h2⟩ := o.exact hr
  rw [eq,←en,hr.cancel unit] at h1 h2
  exact exact_odd hr h1 h2

#print axioms bridge
end LucasCube
