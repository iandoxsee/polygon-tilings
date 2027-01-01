import Std

/-! Primitive parts for the Lucas recurrence, using only Lean Std. -/
namespace LayerPrimitive

def Prime (p : Nat) := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p
def Square (n : Nat) := ∃ a, n = a*a
def OddAt (p n : Nat) := ∃ r t : Nat, n = p^(2*r+1)*t ∧ ¬ p ∣ t

variable {p n : Nat}

theorem prime_factor (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : Prime n
    · exact ⟨n,h,Nat.dvd_refl n⟩
    have ex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      apply Classical.byContradiction; intro bad
      apply h
      refine ⟨hn,fun d hd => ?_⟩
      by_cases he : d = 1
      · exact Or.inl he
      exact Or.inr (Classical.byContradiction fun hne => bad ⟨d,hd,he,hne⟩)
    obtain ⟨d,hd,h1,h2⟩ := ex
    have dp := Nat.pos_of_dvd_of_pos hd (by omega)
    have dl := Nat.le_of_dvd (by omega) hd
    obtain ⟨q,hq,hqd⟩ := ih d (by omega) (by omega)
    exact ⟨q,hq,Nat.dvd_trans hqd hd⟩

theorem Prime.split (hp : Prime p) {x y : Nat} (h : p ∣ x*y) :
    p ∣ x ∨ p ∣ y := by
  rcases hp.2 (p.gcd x) (Nat.gcd_dvd_left _ _) with he|he
  · have w := Nat.dvd_gcd (Nat.dvd_mul_right p y) h
    rw [Nat.gcd_mul_right,he,Nat.one_mul] at w
    exact Or.inr w
  · exact Or.inl (he ▸ Nat.gcd_dvd_right p x)

theorem Prime.powfree (hp : Prime p) {a : Nat} (h : ¬p ∣ a) (k : Nat) :
    ¬ p ∣ a^k := by
  induction k with
  | zero => simp [Nat.ne_of_gt hp.1]
  | succ k ih =>
    rw [Nat.pow_succ]
    exact fun w => h ((hp.split w).resolve_left ih)

theorem Prime.cancel (hp : Prime p) {x y : Nat} (hx : ¬p ∣ x) (k : Nat) :
    p^k ∣ x*y ↔ p^k ∣ y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (p^k)]
    constructor
    · intro h
      obtain ⟨z,rfl⟩ := (hp.split (Nat.dvd_trans (Nat.dvd_mul_right p _) h)).resolve_left hx
      rw [Nat.mul_left_comm x, Nat.mul_dvd_mul_iff_left (by have := hp.1; omega)] at h
      exact Nat.mul_dvd_mul_left _ ((ih).mp h)
    exact fun h => Nat.dvd_mul_left_of_dvd h _

theorem OddAt.exact (ho : OddAt p n) (hp : Prime p) :
    ∃ r : Nat, p^(2*r+1) ∣ n ∧ ¬p^(2*r+2) ∣ n := by
  obtain ⟨r,t,rfl,ht⟩ := ho
  refine ⟨r,Nat.dvd_mul_right _ _,?_⟩
  rw [Nat.pow_succ p (2*r+1), Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by have := hp.1; omega))]
  exact ht

theorem odd_nonsquare (hp : Prime p) (ho : OddAt p n) : ¬Square n := by
  obtain ⟨r,t,rfl,ht⟩ := ho
  rintro ⟨a,ha⟩
  induction r generalizing a with
  | zero =>
    simp at ha
    have hb : p ∣ a*a := ha ▸ Nat.dvd_mul_right _ _
    obtain ⟨b,rfl⟩ := (hp.split hb).elim id id
    apply ht
    exact ⟨b*b,Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega : 0 < p) (by grind)⟩
  | succ r ih =>
    rw [show 2*(r+1)+1 = 2 + (2*r+1) by omega, Nat.pow_add] at ha
    have hb : p ∣ a*a := by rw [←ha,Nat.pow_two]; exact ⟨p*(p^(2*r+1)*t),by grind⟩
    obtain ⟨b,rfl⟩ := (hp.split hb).elim id id
    exact ih b (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by have := hp.1; omega) : 0 < p^2)
      (by grind))

theorem nonsquare_odd (h : ¬ Square n) : ∃ p, Prime p ∧ OddAt p n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hn : 1 < n := by
      have h0 : n ≠ 0 := fun w => h ⟨0,by omega⟩
      have h1 : n ≠ 1 := fun w => h ⟨1,by omega⟩
      omega
    obtain ⟨p,hp,t,ht⟩ := prime_factor hn
    by_cases hd : p ∣ t
    · obtain ⟨u,hu⟩ := hd
      rw [hu] at ht
      have ul : u < n := by
        have pp := hp.1
        have up : 0 < u := by apply Classical.byContradiction; intro hz; simp [show u=0 by omega] at ht; omega
        rw [ht]
        have l := Nat.mul_lt_mul_of_pos_right pp up
        have g := Nat.mul_lt_mul_of_pos_right pp (Nat.mul_pos (by omega : 0 < p) up)
        simp only [Nat.one_mul] at l g
        omega
      have un : ¬ Square u := by
        rintro ⟨x,rfl⟩
        exact h ⟨p*x,by grind⟩
      obtain ⟨q,hq,r,w,hw,hwq⟩ := ih u ul un
      refine ⟨q,hq,?_⟩
      by_cases he : q = p
      · subst q
        exact ⟨r+1,w,by rw [show 2*(r+1)+1 = 2 + (2*r+1) by omega,Nat.pow_add]; grind,hwq⟩
      have hnq : ¬q ∣ p := fun d => he ((hp.2 q d).resolve_left (Nat.ne_of_gt hq.1))
      exact ⟨r,p*p*w,by grind,fun d => hwq ((hq.split d).resolve_left
        (fun z => hnq ((hq.split z).elim id id)))⟩
    exact ⟨p,hp,0,t,by simpa using ht,hd⟩

theorem exact_odd (hp : Prime p) {r : Nat} (d : p^(2*r+1) ∣ n)
    (nd : ¬p^(2*r+2) ∣ n) : OddAt p n := by
  obtain ⟨t,rfl⟩ := d
  rw [Nat.pow_succ p (2*r+1),Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by have := hp.1; omega))] at nd
  exact ⟨r,t,rfl,nd⟩

def U (P Q : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | i+2 => P*U P Q (i+1)-Q*U P Q i

variable {P Q : Int}

theorem cast_dvd {z : Int} : p ∣ z.natAbs ↔ (p:Int) ∣ z := by
  simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs (a:=(p:Int)) (b:=z))

theorem Prime.zsplit (hp : Prime p) {x y : Int} (h : (p:Int) ∣ x*y) :
    (p:Int) ∣ x ∨ (p:Int) ∣ y := by
  rw [←cast_dvd,Int.natAbs_mul] at h
  rw [←cast_dvd,←cast_dvd]
  exact hp.split h

theorem recU (i : Nat) : U P Q (i+2) = P*U P Q (i+1)-Q*U P Q i := rfl

theorem addition (j k : Nat) :
    U P Q (j+k+1) = U P Q (j+1)*U P Q (k+1) - Q*U P Q j*U P Q k := by
  match k with
  | 0 => simp [U]
  | 1 =>
    rw [Nat.add_assoc j 1 1, recU j]
    simp only [U]
    grind
  | k+2 =>
    have ha := addition j k
    have hb := addition j (k+1)
    rw [show j+(k+2)+1=(j+k+1)+2 by omega,recU (j+k+1),
        recU (k+1), recU k]
    rw [show j+(k+1)+1=j+k+1+1 by omega] at hb
    rw [hb,ha,recU k]
    grind

theorem adj (hp : Prime p) (hd : ¬(p:Int) ∣ P^2-4*Q)
    (j : Nat) (h : (p:Int) ∣ U P Q j) : ¬ (p:Int) ∣ U P Q (j+1) := by
  intro h'
  induction j with
  | zero =>
    rw [U,←cast_dvd] at h'
    have q : p ∣ 1 := h'
    have := Nat.eq_one_of_dvd_one q
    have := hp.1
    omega
  | succ j ih =>
    rw [recU j] at h'
    have g := Int.dvd_sub (Int.dvd_trans h (Int.dvd_mul_left P _)) h'
    rw [show P*U P Q (j+1)-(P*U P Q (j+1)-Q*U P Q j)=Q*U P Q j by grind] at g
    rcases hp.zsplit g with q|u
    · have aux : ∀ k : Nat, (p:Int) ∣ U P Q (k+1) → (p:Int) ∣ P ∨ (p:Int) ∣ 1 := by
        intro k hk
        induction k with
        | zero => exact Or.inr hk
        | succ k ih' =>
          rw [recU k] at hk
          have a := Int.dvd_add hk (Int.dvd_trans q (Int.dvd_mul_right Q (U P Q k)))
          rw [show P*U P Q (k+1)-Q*U P Q k+Q*U P Q k=P*U P Q (k+1) by grind] at a
          exact (hp.zsplit a).elim Or.inl ih'
      apply hd
      rcases aux j h with t|t
      · rw [show P^2=P*P by grind]
        exact Int.dvd_sub (Int.dvd_trans t (Int.dvd_mul_right _ _))
          (Int.dvd_trans q (Int.dvd_mul_left _ _))
      exact Int.dvd_trans t (Int.one_dvd _)
    exact ih u h

theorem drop (hp : Prime p) (hd : ¬(p:Int) ∣ P^2-4*Q)
    {d k : Nat} (h : (p:Int) ∣ U P Q d) :
    (p:Int) ∣ U P Q (d+k) ↔ (p:Int) ∣ U P Q k := by
  cases k with
  | zero => simp [h,U]
  | succ k =>
    rw [←Nat.add_assoc,addition]
    have z := Int.dvd_trans (Int.dvd_trans h (Int.dvd_mul_left Q _))
      (Int.dvd_mul_right _ (U P Q k))
    constructor
    · intro w
      have t := Int.dvd_add w z
      rw [Int.sub_add_cancel] at t
      exact (hp.zsplit t).resolve_left (adj hp hd d h)
    exact fun w => Int.dvd_sub (Int.dvd_trans w (Int.dvd_mul_left _ _)) z

theorem rankLaw (hp : Prime p) (hd : ¬(p:Int) ∣ P^2-4*Q)
    {d : Nat} (hdp : 0 < d) (h : (p:Int) ∣ U P Q d)
    (first : ∀ k, 0 < k → k < d → ¬(p:Int) ∣ U P Q k) (j : Nat) :
    (p:Int) ∣ U P Q j ↔ d ∣ j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h0 : j = 0
    · subst j; simp [U]
    by_cases lt : j < d
    · simp [first j (by omega) lt, Nat.not_dvd_of_pos_of_lt (by omega : 0 < j) lt]
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
    rw [drop hp hd h,ih a (by omega)]
    constructor
    · exact fun hh => Nat.dvd_add (Nat.dvd_refl _) hh
    intro hh
    simpa using Nat.dvd_sub hh (Nat.dvd_refl d)

theorem firstLaw (hp : Prime p) (hd : ¬(p:Int) ∣ P^2-4*Q)
    {d : Nat} (hdp : 0 < d) (h : (p:Int) ∣ U P Q d) :
    ∃ r, 0 < r ∧ r ≤ d ∧ ∀ j : Nat, (p:Int) ∣ U P Q j ↔ r ∣ j := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases first : ∀ k, 0 < k → k < d → ¬(p:Int) ∣ U P Q k
    · exact ⟨d,hdp,Nat.le_refl _,rankLaw hp hd hdp h first⟩
    have small : ∃ k, 0 < k ∧ k < d ∧ (p:Int) ∣ U P Q k := by
      apply Classical.byContradiction
      intro no
      exact first (fun k h1 h2 h3 => no ⟨k,h1,h2,h3⟩)
    obtain ⟨k,kp,kl,kh⟩ := small
    obtain ⟨r,rp,rk,rd⟩ := ih k kl kp kh
    exact ⟨r,rp,by omega,rd⟩

theorem maximal (pos : 0 < n) (hp : Prime p) (hd : ¬(p:Int) ∣ P^2-4*Q)
    (h : (p:Int) ∣ U P Q n) :
    (∀ k, 0 < k → k < n → ¬(p:Int) ∣ U P Q k) ↔
    ∀ q, Prime q → q ∣ n → ¬(p:Int) ∣ U P Q (n/q) := by
  constructor
  · intro first q hq qn
    by_cases hn : 0 < n
    · exact first _ (Nat.div_pos (Nat.le_of_dvd hn qn) (by have := hq.1; omega))
        (Nat.div_lt_self hn hq.1)
    omega
  intro clean k kp kl hit
  obtain ⟨r,rp,rk,rank⟩ := firstLaw hp hd kp hit
  have rn := (rank n).mp h
  have big : 1 < n/r := by
    have l := Nat.mul_div_cancel' rn
    by_cases hx : n/r = 0
    · rw [hx,Nat.mul_zero] at l; omega
    by_cases hy : n/r = 1
    · rw [hy,Nat.mul_one] at l; omega
    exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hx,hy⟩
  obtain ⟨q,hq,hdiv⟩ := prime_factor big
  have dq := (Nat.dvd_div_iff_mul_dvd rn).mp hdiv
  have qn := Nat.dvd_trans (Nat.dvd_mul_left q r) dq
  exact clean q hq qn ((rank _).mpr ((Nat.dvd_div_iff_mul_dvd qn).mpr
      (by rw [Nat.mul_comm]; exact dq)))

def cuts (P Q : Int) (n : Nat) : List Nat → Nat
  | [] => (P^2-4*Q).natAbs
  | q::s => (U P Q (n/q)).natAbs * cuts P Q n s

def Complete (n : Nat) (qs : List Nat) : Prop :=
  ∀ q, q ∈ qs ↔ Prime q ∧ q ∣ n

theorem cleanCuts (hp : Prime p) (s : List Nat) :
    (¬p ∣ cuts P Q n s) ↔ (¬(p:Int) ∣ P^2-4*Q) ∧
    ∀ q ∈ s, ¬(p:Int) ∣ U P Q (n/q) := by
  induction s with
  | nil => simp [cuts,cast_dvd]
  | cons q s ih =>
    rw [cuts]
    constructor
    · intro h
      have h1 := ih.mp (fun b => h (Nat.dvd_mul_left_of_dvd b _))
      refine ⟨h1.1,fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with he|he
      · subst j
        exact fun b => h (Nat.dvd_mul_right_of_dvd (cast_dvd.mpr b) _)
      exact h1.2 _ he
    rintro ⟨hd,hu⟩ h
    rcases hp.split h with f|f
    · exact hu q (by simp) (cast_dvd.mp f)
    exact (ih.mpr ⟨hd,fun j hj => hu j (by simp [hj])⟩) f

theorem avoid (hn : 0 < n) (hp : Prime p) (hnp : (p:Int) ∣ U P Q n)
    {s : List Nat} (cs : Complete n s) :
    (¬p ∣ cuts P Q n s) ↔ (¬(p:Int) ∣ P^2-4*Q) ∧
      ∀ j, 0 < j → j < n → ¬(p:Int) ∣ U P Q j := by
  rw [cleanCuts hp]
  constructor
  · rintro ⟨hd,h⟩
    exact ⟨hd,(maximal hn hp hd hnp).mpr (fun q hq qn => h q ((cs q).mpr ⟨hq,qn⟩))⟩
  rintro ⟨hd,h⟩
  exact ⟨hd,fun q mem => (maximal hn hp hd hnp).mp h q
    ((cs q).mp mem).1 ((cs q).mp mem).2⟩

def wash (w a : Nat) : Nat → Nat
  | 0 => a
  | k+1 => if a.gcd w = 1 then a else wash w (a / a.gcd w) k

theorem wash_preserves {w : Nat} (hp : Prime p) (h : ¬p ∣ w)
    (i a k : Nat) : p^i ∣ wash w a k ↔ p^i ∣ a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [wash]
    split
    · rfl
    rw [ih]
    have no : ¬p ∣ a.gcd w := fun v => h (Nat.dvd_trans v (Nat.gcd_dvd_right _ _))
    have eq := hp.cancel (y:=a/a.gcd w) no i
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at eq
    exact eq.symm

theorem wash_complete (w a k : Nat) (ha : 0 < a) (bound : a ≤ k) :
    (wash w a k).gcd w = 1 := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    rw [wash]
    split
    · assumption
    rename_i notone
    have d := Nat.gcd_dvd_left a w
    have g := Nat.pos_of_dvd_of_pos d ha
    have l := Nat.div_lt_self ha (show 1 < a.gcd w by omega)
    exact ih _ (Nat.div_pos (Nat.le_of_dvd ha d) g) (Nat.le_of_lt_succ
      (Nat.lt_of_lt_of_le l bound))

def HasWitness (P Q : Int) (n : Nat) : Prop :=
  ∃ p r : Nat, Prime p ∧ (¬(p:Int) ∣ P^2-4*Q) ∧
    (∀ j, 0 < j → j < n → ¬(p:Int) ∣ U P Q j) ∧
    (p:Int)^(2*r+1) ∣ U P Q n ∧ ¬(p:Int)^(2*r+2) ∣ U P Q n

theorem intpow {x : Int} {i : Nat} :
    p^i ∣ x.natAbs ↔ (p:Int)^i ∣ x := by
  simpa only [Int.natAbs_pow,Int.natAbs_natCast] using
    (Int.natAbs_dvd_natAbs (a:=(p:Int)^i) (b:=x))

theorem witness_iff {s : List Nat} (cs : Complete n s) (hn : 0 < n) (k : Nat)
    (clean : (wash (cuts P Q n s) (U P Q n).natAbs k).gcd (cuts P Q n s) = 1) :
    HasWitness P Q n ↔ ¬ Square (wash (cuts P Q n s) (U P Q n).natAbs k) := by
  constructor
  · rintro ⟨q,r,hq,hd,first,h1,h2⟩
    have uq : (q:Int) ∣ U P Q n := by
      rw [Int.pow_succ] at h1
      exact Int.dvd_trans (Int.dvd_mul_left _ _) h1
    have good := (avoid hn hq uq cs).mpr ⟨hd,first⟩
    exact odd_nonsquare hq (exact_odd hq (r:=r)
      ((wash_preserves hq good _ _ _).mpr (intpow.mpr h1))
      (fun h => h2 (intpow.mp ((wash_preserves hq good _ _ _).mp h))))
  intro h
  obtain ⟨q,hq,ho⟩ := nonsquare_odd h
  obtain ⟨r,h1,h2⟩ := ho.exact hq
  have good : ¬ q ∣ cuts P Q n s := by
    intro hbad
    have hc := Nat.dvd_gcd (Nat.dvd_trans (Nat.pow_dvd_pow q
      (show 1 ≤ 2*r+1 by omega)) h1) (by simpa only [Nat.pow_one] using hbad : q^1 ∣ cuts P Q n s)
    rw [clean,Nat.pow_one] at hc
    exact (Nat.ne_of_gt hq.1) (Nat.eq_one_of_dvd_one hc)
  rw [wash_preserves hq good,intpow] at h1 h2
  have uq : (q:Int) ∣ U P Q n := by
    rw [Int.pow_succ] at h1
    exact Int.dvd_trans (Int.dvd_mul_left _ _) h1
  have ok := (avoid hn hq uq cs).mp good
  exact ⟨q,r,hq,ok.1,ok.2,h1,h2⟩

theorem complete_test {s : List Nat} (cs : Complete n s) (hn : 0 < n)
    (hu : 0 < (U P Q n).natAbs) :
    HasWitness P Q n ↔
      ¬ Square (wash (cuts P Q n s) (U P Q n).natAbs (U P Q n).natAbs) :=
  witness_iff cs hn _ (wash_complete _ _ _ hu (Nat.le_refl _))

#print axioms complete_test
#print axioms witness_iff
end LayerPrimitive

namespace LayerPrimitive

def primeTest (q : Nat) : Bool :=
  decide (1 < q) && (List.range (q+1)).all fun d => decide (d ∣ q → d=1 ∨ d=q)

theorem primeTest_iff (q : Nat) : primeTest q = true ↔ Prime q := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨h,ok⟩
    exact ⟨h,fun d hd => ok d (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd)) hd⟩
  rintro ⟨h,ok⟩
  exact ⟨h,fun d _ => ok d⟩

def factors (n : Nat) := (List.range (n+1)).filter fun q => primeTest q && decide (q ∣ n)

theorem factors_complete {n : Nat} (hn : 0 < n) : Complete n (factors n) := by
  intro q
  simp only [factors,List.mem_filter,List.mem_range,Bool.and_eq_true,primeTest_iff,
    decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn h.2),h⟩⟩

def pair (P Q : Int) : Nat → Int × Int
  | 0 => (0,1)
  | n+1 => let (a,b) := pair P Q n; (b,P*b-Q*a)

theorem pair_ok (P Q : Int) (n : Nat) :
    pair P Q n = (U P Q n,U P Q (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pair,ih]; rfl

def weight (P Q : Int) (n : Nat) : List Nat → Nat
  | [] => (P^2-4*Q).natAbs
  | q::s => (pair P Q (n/q)).1.natAbs * weight P Q n s

theorem weight_ok (P Q : Int) (n : Nat) (s : List Nat) :
    weight P Q n s = cuts P Q n s := by
  induction s with
  | nil => rfl
  | cons q s ih => rw [weight,pair_ok,ih]; rfl

def residual (P Q : Int) (n k : Nat) : Nat :=
  wash (weight P Q n (factors n)) (pair P Q n).1.natAbs k

theorem certify (P Q : Int) (n k : Nat) (hn : 0 < n)
    (clean : (residual P Q n k).gcd (weight P Q n (factors n)) = 1) :
    HasWitness P Q n ↔ ¬Square (residual P Q n k) := by
  unfold residual at *
  rw [weight_ok,pair_ok] at clean ⊢
  exact witness_iff (factors_complete hn) hn k clean

theorem certifyGap (P Q : Int) (n k t : Nat) (hn : 0 < n)
    (clean : (residual P Q n k).gcd (weight P Q n (factors n)) = 1)
    (lo : t*t < residual P Q n k)
    (hi : residual P Q n k < (t+1)*(t+1)) : HasWitness P Q n := by
  apply (certify _ _ _ _ hn clean).mpr
  rintro ⟨x,hx⟩
  rw [hx] at lo hi
  by_cases ht : x ≤ t
  · exact Nat.not_lt_of_le (Nat.mul_self_le_mul_self ht) lo
  exact Nat.not_lt_of_le (Nat.mul_self_le_mul_self (show t+1 ≤ x by omega)) hi

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem boundary30 : ¬ HasWitness 1 2 30 := by
  intro w
  exact (certify 1 2 30 2 (by decide) (by decide +kernel)).mp w ⟨1,by decide +kernel⟩

theorem above31 : HasWitness 1 2 31 := by
  apply certifyGap 1 2 31 0 84 <;> decide +kernel

theorem above36 : HasWitness 1 2 36 := by
  apply certifyGap 1 2 36 2 6 <;> decide +kernel

theorem above60 : HasWitness 1 2 60 := by
  apply certifyGap 1 2 60 1 7 <;> decide +kernel

#print axioms certifyGap
#print axioms boundary30
#print axioms above31
#print axioms above36
#print axioms above60
end LayerPrimitive
