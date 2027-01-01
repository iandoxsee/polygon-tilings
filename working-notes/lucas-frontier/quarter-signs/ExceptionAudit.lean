import LucasTwist
import SquareClass
import ContactBudget

/-! An exact audit for the final layer, built from the recurrence alone.
    Neither a cyclotomic factorization nor the existence of an external height
    bound is assumed. -/
open LayerPrimitive LucasSquareClass LucasTwist LucasContact
namespace ExceptionAudit

variable {P Q A C : Int} {n p q : Nat}

def old (P Q : Int) (n : Nat) : List Nat → Nat
  | [] => 1
  | q::s => (U P Q (n/q)).natAbs.lcm (old P Q n s)

theorem mem_old {s : List Nat} (h : q ∈ s) : (U P Q (n/q)).natAbs ∣ old P Q n s := by
  induction s with
  | nil => simp at h
  | cons j js ih =>
    rw [old]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.dvd_lcm_left _ _
    exact Nat.dvd_trans (ih h) (Nat.dvd_lcm_right _ _)

theorem old_dvd {s : List Nat} (h : ∀ q ∈ s, q ∣ n) :
    old P Q n s ∣ (U P Q n).natAbs ∧ old P Q n s ∣ cuts P Q n s := by
  induction s with
  | nil => simp [old]
  | cons q s ih =>
    obtain ⟨a,b⟩ := ih (fun j hj => h j (by simp [hj]))
    rw [old,cuts]
    refine ⟨Nat.lcm_dvd ?_ a,Nat.dvd_trans (Nat.lcm_dvd_mul _ _) (Nat.mul_dvd_mul_left _ b)⟩
    obtain ⟨k,_,_,e,_⟩ := LucasLift.linear P Q (n/q) q
    rw [Nat.div_mul_cancel (h q (by simp))] at e
    exact Int.natAbs_dvd_natAbs.mpr ⟨k,e⟩

def last (P Q : Int) (n : Nat) := (U P Q n).natAbs / old P Q n (factors n)

theorem actual (P Q : Int) (hn : 0<n) (nz : U P Q n ≠ 0) :
    ∃ A C, Layer P Q n A C ∧ A.natAbs = last P Q n := by
  let c := old P Q n (factors n)
  obtain ⟨lo,hi⟩ := old_dvd (P:=P) (Q:=Q) (fun q h => ((factors_complete hn q).mp h).2)
  have d : (c:Int) ∣ U P Q n := by rw [← cast_dvd]; exact lo
  obtain ⟨x,hx⟩ := d
  refine ⟨x,(c:Int),⟨by rw [hx,Int.mul_comm],?_,by rw [Int.natAbs_natCast];exact hi⟩,?_⟩
  · intro q h qn
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact mem_old ((factors_complete hn q).mpr ⟨h,qn⟩)
  · have ne : c ≠ 0 := fun h => nz (by rw [hx,h];simp)
    apply Nat.eq_div_of_mul_eq_right ne
    rw [hx, Int.natAbs_mul, Int.natAbs_natCast]

theorem candidate (cp : LucasDiscriminant.Coprime P Q) (hn : 0<n)
    (nz : U P Q n ≠ 0) (la : Layer P Q n A C)
    (hp : Prime p) (hit : p ∣ A.natAbs) (pn : p ∣ n) : Candidate n p := by
  have full : (p:Int) ∣ U P Q n := by
    rw [la.factor]
    exact Int.dvd_trans (cast_dvd.mp hit) (Int.dvd_mul_right _ _)
  have law : ∃ d, 0<d ∧ d≤p+1 ∧ ∀ j, (p:Int) ∣ U P Q j ↔ d ∣ j := by
    by_cases hd : (p:Int) ∣ P^2-4*Q
    · exact ⟨p,by have := hp.1; omega,by omega,LucasDiscriminant.ramified hp cp hd⟩
    obtain ⟨d,dp,_,law⟩ := firstLaw hp hd hn full
    exact ⟨d,dp,LucasRank.rank_bound hp hd dp ((law d).mpr (Nat.dvd_refl _))
      (fun j hj jl z => Nat.not_dvd_of_pos_of_lt hj jl ((law _).mp z)),law⟩
  obtain ⟨d,dp,bd,law⟩ := law
  obtain ⟨k,e⟩ := (law _).mp full
  refine ⟨hp,pn,small dp e bd ?_⟩
  intro q hq qk
  apply Classical.byContradiction
  intro ne
  have qn : q ∣ n := by rw [e];exact Nat.dvd_mul_left_of_dvd qk _
  have prev := (law (n/q)).mpr (by
    rw [Nat.dvd_div_iff_mul_dvd qn,Nat.mul_comm,e]
    exact Nat.mul_dvd_mul_left _ qk)
  obtain ⟨l,hl,free⟩ := LucasLift.lift hp (LucasDiscriminant.consecutive hp cp)
    prev (distinct hp hq (Ne.symm ne))
  rw [Nat.div_mul_cancel qn] at hl
  obtain ⟨u,hu⟩ := la.lower q hq qn
  have pos : 0 < (U P Q (n/q)).natAbs := by
    apply Int.natAbs_pos.mpr
    exact fun z => nz (by rw [la.factor,hu,z,Int.zero_mul,Int.mul_zero])
  have eq : l = A.natAbs*u.natAbs := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [← hl,la.factor,hu,Int.natAbs_mul,Int.natAbs_mul]
    ac_rfl
  exact free (eq.symm ▸ Nat.dvd_mul_right_of_dvd hit _)

theorem to_layer (hn : 0<n) (la : Layer P Q n A C) (hp : Prime p)
    (hd : ¬(p:Int) ∣ P^2-4*Q) (first : ∀ j, 0 < j → j < n → ¬(p:Int) ∣ U P Q j)
    (hit : (p:Int) ∣ U P Q n) :
    ¬p ∣ n ∧ ∀ i : Nat, (p:Int)^i ∣ U P Q n ↔ p^i ∣ A.natAbs := by
  have clean := (avoid hn hp hit (factors_complete hn)).mpr ⟨hd,first⟩
  have free : ¬p ∣ C.natAbs := fun h => clean (Nat.dvd_trans h la.upper)
  refine ⟨LucasRank.off_index hp hd hn hit first,fun i => ?_⟩
  rw [← intpow,la.factor,Int.natAbs_mul,Nat.mul_comm,hp.cancel free]

theorem odd_layer (cp : LucasDiscriminant.Coprime P Q) (hn : 12<n)
    (nz : U P Q n ≠ 0) (la : Layer P Q n A C) :
    HasWitness P Q n ↔ ¬ Obstruction n A.natAbs := by
  have pos : 0<n := by omega
  constructor
  · rintro ⟨r,i,hr,hd,first,h1,h2⟩ bad
    have hit : (r:Int) ∣ U P Q n := by
      rw [Int.pow_succ] at h1
      exact Int.dvd_trans (Int.dvd_mul_left _ _) h1
    obtain ⟨off,tr⟩ := to_layer pos la hr hd first hit
    have odd := exact_odd hr (r:=i) ((tr _).mp h1) (fun d => h2 ((tr _).mpr d))
    rcases bad with sq|⟨q,hq,sq⟩
    · exact odd_nonsquare hr odd sq
    exact odd_nonsquare hr (odd_mul hr odd (fun h => off (Nat.dvd_trans h hq.2.1))) sq
  intro no
  apply Classical.byContradiction
  intro fail
  have supp := failure_supported cp pos nz la fail
  obtain ⟨r,hr,o⟩ := nonsquare_odd (fun sq => no (Or.inl sq))
  have a := candidate cp pos nz la hr (odd_dvd o) (supp r hr o)
  obtain ⟨q,hq,u⟩ := nonsquare_odd (n:=r*A.natAbs)
    (fun sq => no (Or.inr ⟨r,a,sq⟩))
  have ne : q≠r := by
    intro h
    subst q
    exact LucasCube.not_even hr u (twice o)
  have v := reduce hq hr ne u
  exact ne (unique hn (candidate cp pos nz la hq (odd_dvd v) (supp q hq v)) a)

def PowerfulOff (n a : Nat) := ∀ p, Prime p → ¬p ∣ n → p ∣ a → p^2 ∣ a

theorem simple_layer (cp : LucasDiscriminant.Coprime P Q) (hn : 0<n)
    (nz : U P Q n ≠ 0) (la : Layer P Q n A C) :
    ¬ SimpleWitness P Q n ↔ PowerfulOff n A.natAbs := by
  constructor
  · intro bad p hp off hit
    apply Classical.byContradiction
    intro no
    apply bad
    have clean := off_cuts cp hn nz la hp hit off
    have h : (p:Int) ∣ U P Q n := by
      rw [la.factor]
      exact Int.dvd_trans (cast_dvd.mp hit) (Int.dvd_mul_right _ _)
    obtain ⟨hd,first⟩ := (avoid hn hp h (factors_complete hn)).mp clean
    exact ⟨p,hp,hd,first,h,fun h2 => no (((to_layer hn la hp hd first h).2 2).mp h2)⟩
  · rintro powerful ⟨p,hp,hd,first,h,h2⟩
    obtain ⟨off,tr⟩ := to_layer hn la hp hd first h
    exact h2 ((tr 2).mpr (powerful p hp off (by simpa using (tr 1).mp (by simpa [Int.pow_succ] using h))))

theorem exact_tests (cp : LucasDiscriminant.Coprime P Q) (hn : 12<n) (nz : U P Q n ≠ 0) :
    (HasWitness P Q n ↔ ¬ Obstruction n (last P Q n)) ∧
    (¬ SimpleWitness P Q n ↔ PowerfulOff n (last P Q n)) := by
  obtain ⟨A,C,la,h⟩ := actual P Q (by omega) nz
  rw [← h]
  exact ⟨odd_layer cp hn nz la,simple_layer cp (by omega) nz la⟩

#print axioms exact_tests
end ExceptionAudit

namespace ExceptionAudit
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem split_example :
    last 29 221 18 = 179^3 ∧ HasWitness 29 221 18 ∧ ¬ SimpleWitness 29 221 18 := by
  have val : last 29 221 18 = 179^3 := by decide +kernel
  refine ⟨val,?_,?_⟩
  · apply certifyGap 29 221 18 3 2394 <;> decide +kernel
  obtain ⟨A,C,la,h⟩ := actual 29 221 (n:=18) (by decide) (by decide +kernel)
  rintro ⟨p,hp,hd,first,hit,no⟩
  obtain ⟨_,tr⟩ := to_layer (by decide) la hp hd first hit
  have d : p ∣ 179^3 := by
    rw [← val,← h,← Nat.pow_one p,← tr 1]
    simpa [Int.pow_succ] using hit
  have pd : p ∣ 179 := Classical.byContradiction (fun bad => hp.powfree bad 3 d)
  apply no
  apply (tr 2).mpr
  rw [h,val]
  rw [Nat.pow_succ 179 2, Nat.pow_two, Nat.pow_two]
  exact Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul pd pd) _

#print axioms split_example
end ExceptionAudit

namespace ExceptionAudit
variable {P Q A C : Int} {n : Nat}

/-- If the tests disagree then an off-index prime cube occurs already in
    the final layer. This lower bound uses the rank estimate alone. -/
theorem discrepancy (hn : 0<n) (la : Layer P Q n A C) (yes : HasWitness P Q n)
    (bad : ¬ SimpleWitness P Q n) :
    ∃ p, Prime p ∧ ¬p ∣ n ∧ n ≤ p+1 ∧ p^3 ∣ A.natAbs := by
  obtain ⟨p,i,hp,hd,first,h1,h2⟩ := yes
  have hit : (p:Int) ∣ U P Q n := by
    rw [Int.pow_succ] at h1
    exact Int.dvd_trans (Int.dvd_mul_left _ _) h1
  have pos : 0<i := by
    by_cases e : i=0
    · subst i
      exact False.elim (bad ⟨p,hp,hd,first,hit,h2⟩)
    omega
  obtain ⟨off,tr⟩ := to_layer hn la hp hd first hit
  exact ⟨p,hp,off,LucasRank.rank_bound hp hd hn hit first,
    Nat.dvd_trans (Nat.pow_dvd_pow p (show 3≤2*i+1 by omega)) ((tr _).mp h1)⟩

theorem near (hn : 0<n) (nz : U P Q n ≠ 0)
    (small : last P Q n < (n-1)^3) :
    HasWitness P Q n ↔ SimpleWitness P Q n := by
  refine ⟨fun yes => ?_, SimpleWitness.hasWitness⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨A,C,la,h⟩ := actual P Q hn nz
  obtain ⟨p,_,_,bound,d⟩ := discrepancy hn la yes bad
  have pos : 0<A.natAbs := Int.natAbs_pos.mpr (fun e => nz (by rw [la.factor,e,Int.zero_mul]))
  rw [← h] at small
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_left (show n-1≤p by omega) 3)
    (Nat.le_of_dvd pos d)) small

#print axioms discrepancy
#print axioms near
end ExceptionAudit
