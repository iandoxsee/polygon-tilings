import LucasTwist
open LayerPrimitive LucasLift LucasCube LucasDiscriminant
namespace ReturnLift

private theorem algebra (a b P t k x y z l : Int)
    (h : l*b=k*t+a*y)
    (g : 2*l*b*b=2*k*t*b-P*a*k*(k-1)*t+a*a*z) :
    2*(l*b+(t+a*a*x)-P*a*l)*b*b =
    2*(k+1)*(t*b)*b-P*a*(k+1)*(k+1-1)*(t*b)+a*a*(b*z+2*x*b*b-2*P*y*b) := by
  have e : 2*(l*b+(t+a*a*x)-P*a*l)*b*b =
      (2*l*b*b)*b+2*(t+a*a*x)*b*b-2*P*a*(l*b)*b := by grind
  rw [e,g,h]
  grind

theorem quadratic (P Q : Int) (d k : Nat) :
    let a := U P Q d
    let b := U P Q (d+1)
    ∃ l x y z : Int, U P Q (d*k) = a*l ∧
      U P Q (d*k+1) = b^k + a*a*x ∧ l*b = (k:Int)*b^k + a*y ∧
      2*l*b*b=2*(k:Int)*b^k*b-P*a*k*((k:Int)-1)*b^k+a*a*z := by
  dsimp only
  induction k with
  | zero => exact ⟨0,0,0,0,by simp [U]⟩
  | succ k ih =>
    obtain ⟨l,x,y,z,h,k1,k2,k3⟩ := ih
    let a := U P Q d
    let b := U P Q (d+1)
    refine ⟨l*b+(b^k+a*a*x)-P*a*l, x*b-Q*l, (y+a*x-P*l)*b,
      b*z+2*x*b*b-2*P*y*b, ?_, ?_, ?_, ?_⟩
    · rw [Nat.mul_succ, step, h,k1]
      unfold a b
      grind
    · rw [Nat.mul_succ, addition,h,k1,Int.pow_succ]
      unfold b
      grind
    · rw [Int.pow_succ,Int.natCast_add,Int.natCast_one]
      unfold a b
      grind
    · rw [Int.pow_succ,Int.natCast_add,Int.natCast_one]
      exact algebra _ _ _ _ _ _ _ _ _ k2 k3

variable {q d : Nat} {P Q : Int}

theorem exactLift (hq : Prime q) (odd : 2<q) (cp : Coprime P Q)
    (h : (q:Int) ∣ U P Q d) :
    ∃ z : Int, U P Q (d*q) = U P Q d * (q:Int) * z ∧ ¬(q:Int) ∣ z := by
  have hb := consecutive hq cp d h
  have nh : ¬(q:Int) ∣ 2 := by
    intro hh
    have l : q ∣ 2 := cast_dvd.mpr hh
    exact Nat.not_dvd_of_pos_of_lt (by decide) odd l
  obtain ⟨l,_,_,z,e,_,_,g⟩ := quadratic P Q d q
  obtain ⟨v,hv⟩ := h
  rw [hv] at g
  let b := U P Q (d+1)
  let c := -P*v*((q:Int)-1)*b^q+v*v*z
  have he : 2*l*b*b = (q:Int) * (2*b^q*b+(q:Int)*c) := by
    unfold c b
    rw [g];grind
  have hl : (q:Int) ∣ l := by
    have hd : (q:Int) ∣ 2*l*b*b := ⟨_,he⟩
    exact (hq.zsplit ((hq.zsplit ((hq.zsplit hd).resolve_right hb)).resolve_right hb)).resolve_left nh
  obtain ⟨u,hu⟩ := hl
  refine ⟨u,by rw [e,hu,Int.mul_assoc],?_⟩
  intro h0
  rw [hu,show 2*((q:Int)*u)*b*b = (q:Int)*(2*u*b*b) by grind] at he
  have eq := Int.eq_of_mul_eq_mul_left (show (q:Int) ≠ 0 by omega) he
  have hd : (q:Int) ∣ 2*u*b*b :=
    Int.dvd_trans (Int.dvd_trans (Int.dvd_trans h0 (Int.dvd_mul_left _ _))
      (Int.dvd_mul_right _ _)) (Int.dvd_mul_right _ _)
  rw [eq] at hd
  have hh := Int.dvd_sub hd (Int.dvd_mul_right (q:Int) c)
  rw [Int.add_sub_cancel] at hh
  have hp := (hq.zsplit ((hq.zsplit hh).resolve_right hb)).resolve_left nh
  have s := cast_dvd.mpr hp
  rw [Int.natAbs_pow] at s
  exact hq.powfree (fun k => hb (cast_dvd.mp k)) q s

#print axioms quadratic
#print axioms exactLift

variable {s : List Nat} {w n : Nat}

theorem face (hq : Prime q) (pr : ∀ a ∈ s, Prime a)
    (law : ∀ j, (q:Int) ∣ U P Q (w*j) ↔ rad s ∣ j) :
    ∃ b, cube P Q w s = b * (U P Q (w*rad s)).natAbs ∧ ¬q ∣ b := by
  induction s generalizing w with
  | nil => exact ⟨1,by simp [rad,cube],fun h => Nat.ne_of_gt hq.1 (Nat.eq_one_of_dvd_one h)⟩
  | cons a s ih =>
    have pos : 0<a := by have := (pr a (by simp)).1; omega
    have alt : ∀ j, (q:Int) ∣ U P Q (w*a*j) ↔ rad s ∣ j := by
      intro j
      rw [Nat.mul_assoc,law,rad,Nat.mul_dvd_mul_iff_left pos]
    obtain ⟨b,eq,hb⟩ := ih (fun x hx => pr x (by simp [hx])) alt
    refine ⟨cube P Q w s*b,by rw [cube,eq,rad,←Nat.mul_assoc,←Nat.mul_assoc],?_⟩
    intro h
    obtain ⟨x,dx,t⟩ := locate hq ((hq.split h).resolve_right hb)
    have l := Nat.dvd_trans ((law _).mp t) dx
    rw [rad,Nat.mul_comm] at l
    have rp : 0<rad s := by
      have gen (t : List Nat) (ht : ∀ k ∈ t, Prime k) : 0<rad t := by
        induction t with
        | nil => exact Nat.zero_lt_one
        | cons j t ih =>
          have := (ht j (by simp)).1
          exact Nat.mul_pos (by omega : 0<j) (ih (fun z hz => ht z (by simp [hz])))
      exact gen s (fun z hz => pr z (by simp [hz]))
    have u := Nat.le_of_dvd rp l
    have v := Nat.mul_lt_mul_of_pos_left (pr a (by simp)).1 rp
    rw [Nat.mul_one] at v
    omega

theorem strip (hq : Prime q) {a : Nat} (ha : 0<a) :
    ∃ i t, a=q^i*t ∧ ¬q ∣ t := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : q ∣ a
    · obtain ⟨v,hv⟩ := h
      have vp : 0<v := by
        by_cases z : v=0
        · rw [z,Nat.mul_zero] at hv;omega
        omega
      have hi := Nat.mul_lt_mul_of_pos_right hq.1 vp
      rw [Nat.one_mul] at hi
      obtain ⟨i,t,e,ht⟩ := ih v (by omega) vp
      exact ⟨i+1,t,by rw [Nat.pow_succ,hv,e];ac_rfl,ht⟩
    exact ⟨0,a,by simp,h⟩

theorem returnOdd (hq : Prime q) (odd : 2<q) (cp : Coprime P Q)
    (pr : ∀ a ∈ s, Prime a) (nq : ¬q ∣ rad s)
    (law : ∀ j, (q:Int) ∣ U P Q (w*j) ↔ rad s ∣ j)
    (nz : U P Q (w*rad s) ≠ 0) : OddAt q (cube P Q w (q::s)) := by
  have gl : (rad s).gcd q=1 :=
    ((hq.2 _ (Nat.gcd_dvd_right _ _))).resolve_right
      (fun h => nq (h ▸ Nat.gcd_dvd_left (rad s) q))
  have alt : ∀ j, (q:Int) ∣ U P Q (w*q*j) ↔ rad s ∣ j := by
    intro j
    rw [Nat.mul_assoc,law]
    refine ⟨fun h => ?_,fun h => Nat.dvd_mul_left_of_dvd h _⟩
    have z := Nat.dvd_gcd (Nat.dvd_mul_right (rad s) j) h
    rw [Nat.gcd_mul_right,gl,Nat.one_mul] at z
    exact z
  obtain ⟨x,hx,ux⟩ := face hq pr law
  obtain ⟨y,hy,uy⟩ := face hq pr alt
  obtain ⟨z,hz,uz⟩ := exactLift hq odd cp ((law (rad s)).mpr (Nat.dvd_refl _))
  obtain ⟨i,t,et,ut⟩ := strip hq (Int.natAbs_pos.mpr nz)
  rw [cube,hx,hy,Nat.mul_right_comm w q,hz,Int.natAbs_mul,Int.natAbs_mul,
    Int.natAbs_natCast,et]
  refine ⟨i,x*y*t*t*z.natAbs,?_,?_⟩
  · rw [Nat.pow_succ,Nat.mul_comm 2 i,Nat.pow_mul,Nat.pow_two];ac_rfl
  · intro h
    have k := (hq.split h).resolve_right (fun u => uz (cast_dvd.mp u))
    exact ux ((hq.split ((hq.split ((hq.split k).resolve_right ut)).resolve_right ut)).resolve_right uy)

theorem returnCriterion (hq : Prime q) (odd : 2<q) (cp : Coprime P Q)
    (hw : 0<w) (hn : 12<n) (en : n=w*rad (q::s))
    (cs : Complete n (q::s)) (nd : (q::s).Nodup)
    (law : ∀ j, (q:Int) ∣ U P Q (w*j) ↔ rad s ∣ j)
    (nz : U P Q (w*rad s) ≠ 0) :
    HasWitness P Q n ↔ ¬Square (q*cube P Q w (q::s)) := by
  have pr : ∀ a ∈ s, Prime a := fun a ha => ((cs a).mp (by simp [ha])).1
  have nq := fun h => (List.nodup_cons.mp nd).1 (hit hq pr h)
  have o := returnOdd hq odd cp pr nq law nz
  have cand := LucasTwist.restriction cp hw (by omega : 0<n) en cs nd hq
    (((cs q).mp (by simp)).2) o
  rw [LucasTwist.dichotomy cp hw hn en cs nd]
  constructor
  · exact fun h k => h (Or.inr ⟨q,cand,k⟩)
  intro h bad
  rcases bad with sq|⟨r,hr,sq⟩
  · exact odd_nonsquare hq o sq
  rw [LucasTwist.unique hn hr cand] at sq
  exact h sq

theorem sampledLaw (hq : Prime q) (nq : ¬q ∣ d) {t : Nat} (ht : 0<t)
    (law : ∀ j, (q:Int) ∣ U P Q j ↔ t*d ∣ j) (a j : Nat) :
    (q:Int) ∣ U P Q (t*q^a*j) ↔ d ∣ j := by
  rw [law,Nat.mul_assoc,Nat.mul_dvd_mul_iff_left ht]
  have gl : d.gcd q=1 := ((hq.2 _ (Nat.gcd_dvd_right _ _))).resolve_right
    (fun h => nq (h ▸ Nat.gcd_dvd_left d q))
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.pow_succ,Nat.mul_comm (q^a),Nat.mul_assoc]
    refine Iff.trans ?_ ih
    refine ⟨fun h => ?_,fun h => Nat.dvd_mul_left_of_dvd h _⟩
    have z := Nat.dvd_gcd (Nat.dvd_mul_right d (q^a*j)) h
    rw [Nat.gcd_mul_right,gl,Nat.one_mul] at z
    exact z

#print axioms returnOdd
#print axioms returnCriterion
#print axioms sampledLaw
end ReturnLift
