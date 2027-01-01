import LayerPrimitive

/-! A uniform split of any index without estimates for primes.
The power cost of the small part depends on a freely chosen tolerance T.
No estimates on heights or number fields are part of this file. -/

open LayerPrimitive
namespace IndexSplit

def prod : List Nat → Nat
  | [] => 1
  | p :: ps => p * prod ps

theorem prod_append (a b : List Nat) : prod (a ++ b) = prod a * prod b := by
  induction a with
  | nil => simp [prod]
  | cons x a ih => simp [prod, ih, Nat.mul_assoc]

theorem mem_dvd {p : Nat} {a : List Nat} (h : p ∈ a) : p ∣ prod a := by
  induction a with
  | nil => simp at h
  | cons x a ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih ht) _

theorem prime_mem {p : Nat} {a : List Nat} (hp : Prime p)
    (ha : ∀ x ∈ a, Prime x) (h : p ∣ prod a) : p ∈ a := by
  induction a with
  | nil => have := hp.1; simp [prod] at h; omega
  | cons x a ih =>
    rcases hp.split (x := x) (y := prod a) h with hx|ht
    · have := ((ha x (by simp)).2 p hx).resolve_left (Nat.ne_of_gt hp.1)
      simp [this]
    · exact List.mem_cons.mpr (.inr (ih (fun y hy => ha y (by simp [hy])) ht))

theorem support_dvd {a : List Nat} {n : Nat} (s : a.Pairwise (· < ·))
    (h : ∀ p ∈ a, Prime p ∧ p ∣ n) : prod a ∣ n := by
  induction a generalizing n with
  | nil => simp [prod]
  | cons p a ih =>
    obtain ⟨hp,u,rfl⟩ := h p (by simp)
    obtain ⟨lt,sa⟩ := List.pairwise_cons.mp s
    apply Nat.mul_dvd_mul_left p
    apply ih sa
    intro q hq
    obtain ⟨pq,dq⟩ := h q (by simp [hq])
    have := lt q hq
    exact ⟨pq, (pq.split dq).resolve_left (fun d =>
      by have := Nat.le_of_dvd (by have := hp.1; omega) d; omega)⟩

theorem support (n : Nat) (hn : 0 < n) :
    ∃ a : List Nat, a.Pairwise (· < ·) ∧ (∀ p, p ∈ a ↔ Prime p ∧ p ∣ n) ∧ prod a ∣ n := by
  classical
  let a := (List.range (n+1)).filter (fun p => decide (Prime p ∧ p ∣ n))
  have s : a.Pairwise (· < ·) :=
    List.pairwise_filter.mpr (List.pairwise_lt_range.imp (fun h _ _ => h))
  have eq (p : Nat) : p ∈ a ↔ Prime p ∧ p ∣ n := by
    simp only [a, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn h.2), h⟩⟩
  exact ⟨a,s,eq,support_dvd s (fun p => (eq p).mp)⟩

theorem span {a : List Nat} {b x : Nat} (s : a.Pairwise (· < ·))
    (h : ∀ p ∈ a, b ≤ p) (g : ∀ p ∈ a, p < x) (bx : b ≤ x) :
    b + a.length ≤ x := by
  induction a generalizing b with
  | nil => simpa
  | cons p a ih =>
    obtain ⟨lt,sa⟩ := List.pairwise_cons.mp s
    have h1 := h p (by simp)
    have h2 := g p (by simp)
    have := ih (b := p+1) sa lt (fun q hq => g q (by simp [hq])) (by omega)
    simp only [List.length_cons]
    omega

theorem upper {a : List Nat} {b : Nat} (h : ∀ p ∈ a, p ≤ b) : prod a ≤ b ^ a.length := by
  induction a with
  | nil => simp [prod]
  | cons x a ih =>
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun q hq => h q (by simp [hq])))

theorem lower {a : List Nat} {b : Nat} (h : ∀ p ∈ a, b ≤ p) : b ^ a.length ≤ prod a := by
  induction a with
  | nil => simp [prod]
  | cons x a ih =>
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun q hq => h q (by simp [hq])))

theorem cut (a : List Nat) (t : Nat) :
    ∃ l r : List Nat, a = l ++ r ∧ (∀ p ∈ l, p < t) ∧
      (a.Pairwise (· < ·) → ∀ p ∈ r, t ≤ p) := by
  induction a with
  | nil => exact ⟨[],[],by simp⟩
  | cons x a ih =>
    obtain ⟨l,r,eq,hl,hr⟩ := ih
    by_cases h : x < t
    · exact ⟨x::l,r,by simp [eq],by simp [h]; exact hl,fun s => hr (List.pairwise_cons.mp s).2⟩
    · refine ⟨[],x::a,rfl,by simp,?_⟩
      intro s p hp
      rcases List.mem_cons.mp hp with rfl|hh
      · omega
      · have := (List.pairwise_cons.mp s).1 p hh
        omega

theorem partition (a : List Nat) (t : Nat) :
    ∃ b c : List Nat, a = b ++ c ∧ b.length ≤ t*c.length ∧ t*c.length ≤ t+b.length := by
  let j := (a.length+t)/(t+1)
  have e := Nat.div_add_mod (a.length+t) (t+1)
  have g := Nat.mod_lt (a.length+t) (by omega : 0 < t+1)
  change (t+1)*j + _ = _ at e
  rw [Nat.add_mul,Nat.one_mul] at e
  have g1 : j ≤ a.length := by
    by_cases h : j = 0
    · omega
    · have := Nat.le_mul_of_pos_right t (Nat.pos_of_ne_zero h)
      omega
  refine ⟨a.take (a.length-j),a.drop (a.length-j),(List.take_append_drop _ _).symm,?_⟩
  simp only [List.length_take, List.length_drop, Nat.sub_sub_self g1, Nat.min_eq_left (Nat.sub_le _ _)]
  omega

theorem compare {a b : List Nat} {t : Nat} (s : (a++b).Pairwise (· < ·))
    (hb : ∀ p ∈ b, 0 < p) (len : a.length ≤ t*b.length) :
    prod a ≤ prod b ^ t := by
  cases b with
  | nil =>
    simp at len
    simp [len,prod]
  | cons x b =>
    obtain ⟨_,sb,lt⟩ := List.pairwise_append.mp s
    have hx := hb x (by simp)
    have gt : ∀ p ∈ x::b, x ≤ p := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hh
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp sb).1 p hh)
    calc
      prod a ≤ x ^ a.length := upper (fun p hp => Nat.le_of_lt (lt p hp x (by simp)))
      _ ≤ x ^ (t*(x::b).length) := Nat.pow_le_pow_right hx len
      _ = (x ^ (x::b).length)^t := by rw [Nat.mul_comm, Nat.pow_mul]
      _ ≤ prod (x::b)^t := Nat.pow_le_pow_left (lower gt) t

theorem reciprocalAux {L : List Nat} {A k : Nat} (b : ∀ p ∈ L, A ≤ p) :
    A * (L.map (fun p => k / p)).sum ≤ L.length * k := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add,
      Nat.add_mul, Nat.one_mul]
    rw [Nat.add_comm (L.length*k)]
    apply Nat.add_le_add _ (ih (fun q hq => b q (by simp [hq])))
    exact Nat.le_trans (Nat.mul_le_mul_right _ (b p (by simp)))
      (by rw [Nat.mul_comm]; apply Nat.div_mul_le_self)

theorem reciprocal {L : List Nat} {t : Nat} (k : Nat)
    (h : ∀ p ∈ L, t*L.length ≤ p) : t * (L.map (fun p => k/p)).sum ≤ k := by
  by_cases z : L.length = 0
  · have := List.eq_nil_of_length_eq_zero z
    simp [this]
  have aux := reciprocalAux (k := k) h
  rw [Nat.mul_comm t, Nat.mul_assoc] at aux
  exact Nat.le_of_mul_le_mul_left aux (Nat.pos_of_ne_zero z)

structure Split (n t m k : Nat) (L : List Nat) : Prop where
  eq : n = m*k
  posM : 0 < m
  posK : 0 < k
  size : m ≤ t^t * k^t
  sorted : L.Pairwise (· < ·)
  mem : ∀ p, p ∈ L ↔ Prime p ∧ p ∣ k ∧ ¬ p ∣ m
  large : ∀ p ∈ L, t * L.length ≤ p
  mass : t * (L.map (fun p => k/p)).sum ≤ k
  count : 2^L.length ≤ k

/-- A small field part, with all uncontrolled prime divisors together costing at most 1/t. -/
theorem splitIndex {n t : Nat} (hn : 0 < n) (ht : 0 < t) :
    ∃ (m k : Nat) (L : List Nat), Split n t m k L := by
  obtain ⟨a,sa,ha,da⟩ := support n hn
  obtain ⟨l,r,rfl,hl,hr⟩ := cut a t
  specialize hr sa
  obtain ⟨b,L,rfl,len,rev⟩ := partition r t
  have small : prod l ≤ t^t := by
    have hlen := span (b := 0) (List.pairwise_append.mp sa).1
      (fun p _ => Nat.zero_le p) hl (Nat.zero_le t)
    exact Nat.le_trans (upper (fun p hp => Nat.le_of_lt (hl p hp)))
      (Nat.pow_le_pow_right ht (by omega))
  have sbL := (List.pairwise_append.mp sa).2.1
  obtain ⟨sb,sL,lt⟩ := List.pairwise_append.mp sbL
  have bot : ∀ p ∈ L, t ≤ p := fun p hp => hr p (List.mem_append.mpr (.inr hp))
  have big : ∀ p ∈ L, t * L.length ≤ p := by
    intro p hp
    exact Nat.le_trans rev (span sb (fun q hq => hr q (List.mem_append.mpr (.inl hq)))
      (fun q hq => lt q hq p hp) (bot p hp))
  have middle := compare sbL (fun p hp => Nat.lt_of_lt_of_le ht (bot p hp)) len
  rw [← List.append_assoc] at sa ha da
  rw [prod_append] at da
  obtain ⟨w,hw⟩ := da
  rw [Nat.mul_assoc] at hw
  let k := prod L * w
  let m := prod (l++b)
  have eq : n = m*k := hw
  have pos : 0 < k := by
    apply Nat.pos_of_ne_zero; intro z
    have zz : k = 0 := by omega
    rw [zz,Nat.mul_zero] at eq
    omega
  have posm : 0 < m := Nat.pos_of_dvd_of_pos ⟨k,eq⟩ hn
  have dk : prod L ∣ k := Nat.dvd_mul_right _ _
  have pk : prod L ≤ k := Nat.le_of_dvd pos dk
  have ap : ∀ p ∈ l++b, Prime p := fun p hp =>
    ((ha p).mp (List.mem_append.mpr (.inl hp))).1
  have lp : ∀ p ∈ L, Prime p := fun p hp =>
    ((ha p).mp (List.mem_append.mpr (.inr hp))).1
  refine ⟨m,k,L,eq,posm,pos,?_,sL,?_,big,reciprocal k big,?_⟩
  · unfold m
    rw [prod_append]
    exact Nat.mul_le_mul small (Nat.le_trans middle (Nat.pow_le_pow_left pk t))
  · intro p
    constructor
    · intro hp
      refine ⟨lp p hp,Nat.dvd_trans (mem_dvd hp) dk,?_⟩
      intro d
      have bad := (List.pairwise_append.mp sa).2.2 p (prime_mem (lp p hp) ap d) p hp
      omega
    · rintro ⟨pr,d,nd⟩
      have inlist := (ha p).mpr ⟨pr,Nat.dvd_trans d ⟨m,by rw [eq,Nat.mul_comm]⟩⟩
      exact (List.mem_append.mp inlist).resolve_left (fun hh => nd (mem_dvd hh))
  · exact Nat.le_trans (lower (fun p hp => (lp p hp).1)) pk

#print axioms splitIndex

theorem Split.n_le {n t m k : Nat} {L : List Nat} (s : Split n t m k L) :
    n ≤ t^t * k^(t+1) := by
  rw [s.eq, Nat.pow_succ, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ s.size

theorem Split.k_positive_gap {n t m k A : Nat} {L : List Nat} (s : Split n t m k L)
    (hn : t^t * A^(t+1) < n) : A < k := by
  apply Nat.lt_of_not_ge
  intro small
  have aux := Nat.mul_le_mul_left (t^t) (Nat.pow_le_pow_left small (t+1))
  exact Nat.not_lt_of_ge (Nat.le_trans s.n_le aux) hn

/-- The exact threshold after squaring the real obstruction. -/
theorem tail {n m k C : Nat} {L : List Nat} (s : Split n 2 m k L)
    (hn : 4*(360*(C+1))^6 < n) : (1800*(C+1))^2 < 25*k := by
  have aux : (360*(C+1))^2 < k := by
    apply s.k_positive_gap
    rw [← Nat.pow_mul]
    exact hn
  rw [show 1800 * (C+1) = 5 * (360 * (C+1)) by omega, Nat.mul_pow]
  exact Nat.mul_lt_mul_of_pos_left aux (by decide)

/-- Integer version allowing E up to 2√k for upward rounding. -/
theorem budget {n k m C H E : Nat} {L : List Nat} (s : Split n 2 m k L)
    (hH : 0 < H) (hE : E^2 ≤ 4*k) (hn : 4*(720*(C+1))^6 < n) :
    1800*(C+1)*E*H < 5*k*H := by
  have aux : (720*(C+1))^2 < k := by
    apply s.k_positive_gap
    rw [← Nat.pow_mul]
    exact hn
  have sq : (360*(C+1)*E)^2 < k^2 := by
    calc
      _ = (360*(C+1))^2*E^2 := Nat.mul_pow _ _ _
      _ ≤ (360*(C+1))^2*(4*k) := Nat.mul_le_mul_left _ hE
      _ = (720*(C+1))^2*k := by
        rw [show 720*(C+1) = 360*(C+1)*2 by omega, Nat.mul_pow _ 2, Nat.mul_assoc ((360 * (C+1))^2) (2^2)]
      _ < k*k := Nat.mul_lt_mul_of_pos_right aux s.posK
      _ = k^2 := (Nat.pow_two _).symm
  have small : 360*(C+1)*E < k :=
    Nat.lt_of_not_ge (fun h => Nat.not_lt_of_ge (Nat.pow_le_pow_left h 2) sq)
  rw [show 1800 * (C+1) = 5 * (360 * (C+1)) by omega, Nat.mul_assoc 5 _ E]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left small (by decide)) hH

#print axioms tail
#print axioms budget
end IndexSplit
