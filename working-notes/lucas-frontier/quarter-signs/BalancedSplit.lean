import BoxSplit

open LayerPrimitive IndexSplit BoxSplit
namespace Granville
variable {n m k : Nat} {L : List Nat}

/-- A uniform saving after paying 10 height units for the discarded primes
and ramification, with the field part only linear in the remaining part. -/
structure Balanced (n m k : Nat) (L : List Nat) : Prop extends Parts n m k L where
  size : m ≤ 9*k
  slack : 33 * ((L.map (fun p => k/p)).sum + 10) ≤ 32*k
  count : 2^L.length ≤ k

private theorem oddGap {p q : Nat} (hp : Prime p) (hq : Prime q) (h : p < q) (t : 2 < p) :
    p + 2 ≤ q := by
  have np : ¬2 ∣ p := fun h => by have := hp.2 2 h; omega
  have nq : ¬2 ∣ q := fun h => by have := hq.2 2 h; omega
  omega

private theorem room {b : List Nat} {p x : Nat} (hp : Prime p) (hx : Prime x)
    (big : 2 < x) (s : b.Pairwise (· < ·)) (lo : ∀ j ∈ b, Prime j ∧ x < j)
    (hi : ∀ j ∈ b, j < p) (xp : x < p) : x + 2*(b.length+1) ≤ p := by
  induction b generalizing x with
  | nil => simpa using oddGap hx hp xp big
  | cons y b ih =>
    obtain ⟨hy,yl⟩ := lo y (by simp)
    have t := oddGap hx hy yl big
    obtain ⟨lt,sb⟩ := List.pairwise_cons.mp s
    have := ih hy (by omega) sb (fun j hj => ⟨(lo j (by simp [hj])).1,lt j hj⟩)
      (fun j hj => hi j (by simp [hj])) (hi y (by simp))
    rw [List.length_cons]
    omega

private theorem minPrime {b : List Nat} {p : Nat} (hp : Prime p)
    (s : b.Pairwise (· < ·)) (pr : ∀ j ∈ b, Prime j) (hi : ∀ j ∈ b, j < p) :
    3*(b.length+1) ≤ 2*p := by
  match b with
  | [] => simp; have := hp.1; omega
  | [x] => have := (pr x (by simp)).1; have := hi x (by simp); simp; omega
  | x::y::t =>
    obtain ⟨lt,st⟩ := List.pairwise_cons.mp s
    have hy := pr y (by simp)
    have ly : 2 < y := by have := lt y (by simp); have := (pr x (by simp)).1; omega
    obtain ⟨lt',st'⟩ := List.pairwise_cons.mp st
    have := room hp hy ly st' (fun j hj => ⟨pr j (by simp [hj]),lt' j hj⟩)
      (fun j hj => hi j (by simp [hj])) (hi y (by simp))
    simp only [List.length_cons]
    omega

theorem balanced (hn : 30 < n) : ∃ m k L, Balanced n m k L := by
  obtain ⟨a,sa,ha,da⟩ := support n (by omega)
  obtain ⟨b,L,rfl,len,rev⟩ := IndexSplit.partition a 1
  obtain ⟨sb,sl,sep⟩ := List.pairwise_append.mp sa
  have bp : ∀ p ∈ b, Prime p := fun p h => ((ha p).mp (List.mem_append.mpr (.inl h))).1
  have lp : ∀ p ∈ L, Prime p := fun p h => ((ha p).mp (List.mem_append.mpr (.inr h))).1
  rw [prod_append] at da
  obtain ⟨w,hw⟩ := da
  rw [Nat.mul_assoc] at hw
  let k := prod L*w
  have eq : n = prod b*k := hw
  have hk : 0 < k := Nat.pos_of_dvd_of_pos ⟨prod b,by rw [eq,Nat.mul_comm]⟩ (by omega : 0 < n)
  have dk : prod L ∣ k := Nat.dvd_mul_right _ _
  have pk := Nat.le_of_dvd hk dk
  have mid := IndexSplit.compare sa (fun p h => by have := (lp p h).1; omega) len
  rw [Nat.pow_one] at mid
  have mk := Nat.le_trans mid pk
  by_cases small : k < 33
  · have hn' := Nat.le_trans (Nat.mul_le_mul mk (Nat.le_refl k)) (Nat.mul_le_mul
      (show k ≤ 32 by omega) (show k ≤ 32 by omega))
    rw [← eq] at hn'
    obtain ⟨m,j,D,t⟩ := BoxSplit.all hn
    have g := t.slack
    have f := t.fraction
    have jj : 11 ≤ j := by omega
    have y := Nat.mul_le_mul_left m jj
    rw [← t.eq] at y
    have c := Nat.pow_le_pow_right (by decide : 0 < 2) t.short
    exact ⟨m,j,D,t.toParts,by omega,by omega,by omega⟩
  have bound : 3*(L.map (fun p => k/p)).sum ≤ 2*k := by
    by_cases zero : L.length = 0
    · rw [List.eq_nil_of_length_eq_zero zero]; simp
    let A := (3*L.length+1)/2
    have low : ∀ p ∈ L, A ≤ p := by
      intro p h
      have := minPrime (lp p h) sb bp (fun j hj => sep j hj p h)
      unfold A
      omega
    have aux := reciprocalAux (k:=k) low
    have a : 3*L.length ≤ 2*A := by unfold A; omega
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero zero)
    rw [← Nat.mul_assoc, Nat.mul_comm L.length 3,Nat.mul_left_comm L.length]
    exact Nat.le_trans (Nat.mul_le_mul_right _ a) (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 aux)
  refine ⟨prod b,k,L,⟨eq,Nat.pos_of_dvd_of_pos ⟨_,eq⟩ (by omega),hk,?_⟩,by omega,by omega,
    Nat.le_trans (IndexSplit.lower (fun p h => (lp p h).1)) pk⟩
  intro p
  constructor
  · intro h
    exact ⟨lp p h,Nat.dvd_trans (mem_dvd h) dk,fun d =>
      Nat.lt_irrefl p (sep p (prime_mem (lp p h) bp d) p h)⟩
  · rintro ⟨pr,d,nd⟩
    have h := (ha p).mpr ⟨pr,Nat.dvd_trans d ⟨prod b,by rw [eq,Nat.mul_comm]⟩⟩
    exact (List.mem_append.mp h).resolve_left (fun u => nd (mem_dvd u))

#print axioms balanced
end Granville
