import IndexSplit

/-! For a fixed index above 30, put all but at most the two largest
distinct prime factors in m. The extra margin pays for varying coefficients. -/
open IndexSplit LayerPrimitive
namespace BoxSplit

structure Parts (n m k : Nat) (L : List Nat) : Prop where
  eq : n = m*k
  posM : 0 < m
  posK : 0 < k
  mem : ∀ p, p ∈ L ↔ Prime p ∧ p ∣ k ∧ ¬ p ∣ m

structure Gap (n m k : Nat) (L : List Nat) : Prop extends Parts n m k L where
  short : L.length ≤ 2
  fraction : 3*(L.map (fun p => k/p)).sum ≤ 2*k
  slack : (L.map (fun p => k/p)).sum + 11 ≤ k

theorem two {n p q k : Nat} {b : List Nat} (hn : 30 < n) (hp : 3 ≤ p)
    (hq : Prime q) (lt : p < q) (s : b.Pairwise (· < ·))
    (small : ∀ i ∈ b, i < p) (pr : ∀ i ∈ b, Prime i)
    (eq : n = prod b*k) (dvd : p*q ∣ k) (hk : 0 < k) :
    k/p + k/q + 11 ≤ k := by
  have q5 : 5 ≤ q := by
    have ne : q ≠ 4 := by
      intro h; subst q
      have := hq.2 2 (by decide)
      omega
    omega
  have lo := Nat.le_of_dvd hk dvd
  have a : k/p ≤ k/3 := Nat.div_le_div_left hp (by decide)
  have bq : k/q ≤ k/5 := Nat.div_le_div_left q5 (by decide : 0 < 5)
  by_cases big : 24 ≤ k
  · omega
  have q7 : q ≥ 7 ∨ q = 5 := by
    have ne : q ≠ 6 := by
      intro h; subst q
      have := hq.2 2 (by decide)
      omega
    omega
  rcases q7 with high|rfl
  · have h21 := Nat.mul_le_mul hp high
    have h7 : k/q ≤ k/7 := Nat.div_le_div_left high (by decide)
    omega
  have p3 : p = 3 ∨ p = 4 := by omega
  rcases p3 with rfl|rfl
  · have sz : prod b ≤ 2 := by
      have h := span (b := 2) s (fun i hi => (pr i hi).1) small (by decide)
      exact Nat.le_trans (upper (b := 2) (fun i hi => Nat.le_of_lt_succ (small i hi)))
        (Nat.pow_le_pow_right (by decide) (show b.length ≤ 1 by omega))
    have := Nat.mul_le_mul_right k sz
    omega
  · have h20 : 20 ≤ k := lo
    omega

theorem make {n : Nat} (hn : 30 < n) (b L : List Nat)
    (sa : (b++L).Pairwise (· < ·)) (ha : ∀ p, p ∈ b++L ↔ Prime p ∧ p ∣ n)
    (da : prod (b++L) ∣ n) (short : L.length ≤ 2)
    (enough : ∀ k, 0 < k → n = prod b * k → prod L ∣ k →
      3*(L.map (fun p => k/p)).sum ≤ 2*k ∧ (L.map (fun p => k/p)).sum + 11 ≤ k) :
    ∃ m k L, Gap n m k L := by
  rw [prod_append] at da
  obtain ⟨w,hw⟩ := da
  rw [Nat.mul_assoc] at hw
  let k := prod L*w
  have eq : n = prod b*k := hw
  have hk : 0 < k := Nat.pos_of_dvd_of_pos ⟨prod b,by rw [eq,Nat.mul_comm]⟩ (by omega : 0 < n)
  have dk : prod L ∣ k := Nat.dvd_mul_right _ _
  refine ⟨prod b,k,L,⟨eq,Nat.pos_of_dvd_of_pos ⟨_,eq⟩ (by omega),hk,?_⟩,short,(enough k hk eq dk).1,(enough k hk eq dk).2⟩
  have ap : ∀ p ∈ b, Prime p := fun p hp => ((ha p).mp (List.mem_append.mpr (.inl hp))).1
  intro p
  constructor
  · intro hp
    have pr := ((ha p).mp (List.mem_append.mpr (.inr hp))).1
    refine ⟨pr,Nat.dvd_trans (mem_dvd hp) dk,?_⟩
    intro d
    have bad := (List.pairwise_append.mp sa).2.2 p (prime_mem pr ap d) p hp
    omega
  · rintro ⟨pr,d,nd⟩
    have h := (ha p).mpr ⟨pr,Nat.dvd_trans d ⟨prod b,by rw [eq,Nat.mul_comm]⟩⟩
    exact (List.mem_append.mp h).resolve_left (fun hh => nd (mem_dvd hh))

theorem all {n : Nat} (hn : 30 < n) : ∃ m k L, Gap n m k L := by
  obtain ⟨a,sa,ha,da⟩ := support n (by omega)
  generalize h : a.reverse = r
  have hh := congrArg List.reverse h
  rw [List.reverse_reverse] at hh
  subst a
  match r with
  | [] =>
    apply make hn [] [] sa ha da (by decide)
    simp [prod]
    omega
  | [p] =>
    apply make hn [] [p] sa ha da (by simp)
    intro k _ eq _
    have hp := ((ha p).mp (by simp)).1.1
    have : k/p ≤ k/2 := Nat.div_le_div_left hp (by decide)
    simp [prod] at eq ⊢
    omega
  | q::p::r =>
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] at sa ha da
    have hp := ((ha p).mp (by simp)).1
    have hq := ((ha q).mp (by simp)).1
    obtain ⟨sb,sp,sep⟩ := List.pairwise_append.mp sa
    have lt : p < q := (List.pairwise_cons.mp sp).1 q (by simp)
    by_cases t : p = 2
    · subst p
      have e : r.reverse = [] := by
        cases h : r.reverse with
        | nil => rfl
        | cons i b =>
          have hi : i ∈ r.reverse := by simp [h]
          have := ((ha i).mp (by simp [hi])).1.1
          have := sep i hi 2 (by simp)
          omega
      rw [e] at sa ha da
      apply make hn [2] [q] sa ha da (by simp)
      intro k _ eq _
      have : k/q ≤ k/3 := Nat.div_le_div_left lt (by decide)
      simp [prod] at eq ⊢
      omega
    apply make hn r.reverse [p,q] sa ha da (by simp)
    intro k hk eq dvd
    have pr : ∀ i ∈ r.reverse, Prime i := fun i hi => ((ha i).mp (by simp [hi])).1
    simp [prod] at dvd ⊢
    constructor
    · have t1 : k/p ≤ k/3 := Nat.div_le_div_left (by have := hp.1; omega) (by decide)
      have t2 : k/q ≤ k/3 := Nat.div_le_div_left (by have := hp.1; omega) (by decide)
      omega
    exact two hn (by have := hp.1; omega) hq lt sb (fun i hi => sep i hi p (by simp)) pr eq dvd hk

#print axioms all
end BoxSplit
