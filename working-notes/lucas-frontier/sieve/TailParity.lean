import FirstPrimes.AllSigns

/- A final partial period must be very short, or almost full, when
   at most two residue classes escape the parity constraint. -/
namespace FirstPrimes.TailParity
open Finset

def hits (p e a N r : ℕ) : ℕ :=
  ∑ i ∈ range N, if (a + e*i) % p = r then 1 else 0

variable {p e : ℕ}

theorem index_eq (co : p.Coprime e) (a i j : ℕ) :
    (a + e*i) % p = (a + e*j) % p ↔ i % p = j % p := by
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime co (Nat.ModEq.add_left_cancel' a h)
  · intro h
    exact Nat.ModEq.add_left a (Nat.ModEq.mul_left e h)

theorem block (co : p.Coprime e) (a k l j : ℕ) (hl : l ≤ p) (hj : j < p) :
    hits p e a (p*k+l) ((a+e*j)%p) = k + if j < l then 1 else 0 := by
  have partialCount (d : ℕ) (hd : d ≤ p) (b : ℕ) :
      (∑ i ∈ range d, if (a + e*(p*b+i))%p = (a+e*j)%p then 1 else 0) =
        if j < d then 1 else 0 := by
    calc
      _ = ∑ i ∈ range d, if i = j then 1 else 0 := by
        apply sum_congr rfl
        intro i hi
        simp only [index_eq co, add_comm (p*b), Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.mp hi) hd), Nat.mod_eq_of_lt hj]
      _ = _ := by simp only [sum_ite_eq', mem_range]
  have full (b : ℕ) : hits p e a (p*b) ((a+e*j)%p) = b := by
    induction b with
    | zero => simp [hits]
    | succ b ih =>
      unfold hits at *
      rw [Nat.mul_succ, sum_range_add, ih, partialCount p le_rfl, if_pos hj]
  unfold hits at *
  rw [sum_range_add,full,partialCount l hl]

theorem available (co : p.Coprime e) (a b u v : ℕ) (hb : b + 2 < p) :
    ∃ j, b ≤ j ∧ j ≤ b + 2 ∧ (a+e*j)%p ≠ u ∧ (a+e*j)%p ≠ v := by
  have inj (i j : ℕ) (hi : i < p) (hj : j < p)
      (hne : i ≠ j) : (a+e*i)%p ≠ (a+e*j)%p := by
    rw [Ne, index_eq co, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
    exact hne
  have h1 := inj b (b+1) (by omega) (by omega) (by omega)
  have h2 := inj b (b+2) (by omega) hb (by omega)
  have h3 := inj (b+1) (b+2) (by omega) hb (by omega)
  by_contra! h
  have a0 := h b le_rfl (by omega)
  have a1 := h (b+1) (by omega) (by omega)
  have a2 := h (b+2) (by omega) le_rfl
  omega

theorem tail (co : p.Coprime e) (pos : 0 < p) (a N u v bit : ℕ)
    (same : ∀ r, r < p → r ≠ u → r ≠ v → hits p e a N r % 2 = bit) :
    N % p ≤ 2 ∨ p ≤ N % p + 2 := by
  by_contra! bad
  obtain ⟨i, _, hi, iu, iv⟩ := available co a 0 u v (by omega)
  obtain ⟨j, hj, hj', ju, jv⟩ := available co a (N%p) u v bad.2
  have lo := same _ (Nat.mod_lt _ pos) iu iv
  have up := same _ (Nat.mod_lt _ pos) ju jv
  have step (x : ℕ) (hx : x < p) :
      hits p e a N ((a+e*x)%p) = N/p + if x < N%p then 1 else 0 := by
    have h := block co a (N/p) (N%p) x (Nat.mod_lt N pos).le hx
    rwa [Nat.div_add_mod] at h
  rw [step i (by omega), if_pos (by omega)] at lo
  rw [step j (by omega), if_neg (by omega)] at up
  omega


/-- For positions e, 2e, ..., Ne one missing class is zero, which occurs
    last in each full period. The other missing class is v. -/
theorem sharp (co : p.Coprime e) (big : 5 ≤ p) (N v bit : ℕ)
    (same : ∀ r, r < p → r ≠ 0 → r ≠ v → hits p e e N r % 2 = bit) :
    N%p ≤ 1 ∨ p ≤ N%p + 2 := by
  have pos : 0 < p := by omega
  rcases tail co pos e N 0 v bit same with h | h
  · by_contra! bad
    have nz (i : ℕ) (hi : i+1 < p) : (e+e*i)%p ≠ 0 := by
      have end0 : (e+e*(p-1))%p = 0 := by
        rw [add_comm, ← Nat.mul_succ, show (p-1).succ=p by omega, Nat.mul_mod_left]
      intro eq
      have tmp := (index_eq co e i (p-1)).mp (eq.trans end0.symm)
      rw [Nat.mod_eq_of_lt (by omega : i < p),Nat.mod_eq_of_lt (by omega : p-1 < p)] at tmp
      omega
    obtain ⟨i, hi, iv⟩ : ∃ i : ℕ, i < 2 ∧ (e+e*i)%p ≠ v := by
      by_cases hc : (e+e*0)%p = v
      · refine ⟨1, by omega, fun eq => ?_⟩
        have tmp := (index_eq co e 1 0).mp (eq.trans hc.symm)
        rw [Nat.mod_eq_of_lt (by omega : 1 < p),Nat.zero_mod] at tmp
        omega
      · exact ⟨0,by omega,hc⟩
    obtain ⟨j, hj, hj', ju, jv⟩ := available co e (N%p) 0 v (by omega)
    have lo := same _ (Nat.mod_lt _ pos) (nz i (by omega)) iv
    have up := same _ (Nat.mod_lt _ pos) ju jv
    have step (x : ℕ) (hx : x < p) :
        hits p e e N ((e+e*x)%p) = N/p + if x < N%p then 1 else 0 := by
      have hh := block co e (N/p) (N%p) x (Nat.mod_lt N pos).le hx
      rwa [Nat.div_add_mod] at hh
    rw [step i (by omega), if_pos (by omega)] at lo
    rw [step j (by omega), if_neg (by omega)] at up
    omega
  · exact Or.inr h

theorem estimate (co : p.Coprime e) (big : 5 ≤ p) (N v bit q r L : ℕ)
    (same : ∀ x, x < p → x ≠ 0 → x ≠ v → hits p e e N x % 2 = bit)
    (size : N ≤ p*L)
    (lo : e*r*(p*L) ≤ q + e*r*N + e*r)
    (hi : q + e*r*N ≤ e*r*(p*L)) :
    ∃ b : ℕ, q ≤ e*r*(p*b) + 2*(e*r) ∧ e*r*(p*b) ≤ q + 2*(e*r) := by
  have pos : 0 < p := by omega
  have eq := Nat.div_add_mod N p
  obtain ⟨c, hc, c1, c2⟩ : ∃ c, c ≤ L ∧ N ≤ p*c + 1 ∧ p*c ≤ N + 2 := by
    have h : N / p ≤ L := by
      apply Nat.le_of_mul_le_mul_left _ pos
      omega
    rcases sharp co big N v bit same with h1 | h2
    · exact ⟨N/p, h, by omega, by omega⟩
    · by_cases full : N/p = L
      · rw [full] at eq
        exact ⟨L, le_rfl, by omega, by omega⟩
      · refine ⟨N/p+1, by omega, ?_, ?_⟩
        · rw [Nat.mul_add, Nat.mul_one]
          have := Nat.mod_lt N pos
          omega
        · rw [Nat.mul_add, Nat.mul_one]
          omega
  refine ⟨L-c, ?_⟩
  have split : e*r*(p*L) = e*r*(p*(L-c)) + e*r*(p*c) := by
    rw [← Nat.mul_add, ← Nat.mul_add, Nat.sub_add_cancel hc]
  have h1 := Nat.mul_le_mul_left (e*r) c1
  have h2 := Nat.mul_le_mul_left (e*r) c2
  rw [Nat.mul_add,Nat.mul_one] at h1
  rw [Nat.mul_add] at h2
  omega


/-- If the two tested endpoints have equal counts mod two, then
    only an empty block or a block missing zero can remain. -/
theorem endpoints (co : p.Coprime e) (big : 5 ≤ p) (N : ℕ)
    (same : hits p e e N (e%p) % 2 = hits p e e N ((e*(p-1))%p) % 2) :
    N%p = 0 ∨ N%p + 1 = p := by
  have pos : 0 < p := by omega
  have step (x : ℕ) (hx : x < p) :
      hits p e e N ((e+e*x)%p) = N/p + if x < N%p then 1 else 0 := by
    have hh := block co e (N/p) (N%p) x (Nat.mod_lt N pos).le hx
    rwa [Nat.div_add_mod] at hh
  have first := step 0 pos
  have last := step (p-2) (by omega)
  rw [Nat.mul_zero, add_zero] at first
  rw [add_comm e _, ← Nat.mul_succ, show (p-2).succ=p-1 by omega] at last
  by_contra! bad
  have := Nat.mod_lt N pos
  rw [if_pos (by omega)] at first
  rw [if_neg (by omega)] at last
  rw [first, last] at same
  omega

theorem tight (co : p.Coprime e) (big : 5 ≤ p) (N q r L : ℕ)
    (same : hits p e e N (e%p) % 2 = hits p e e N ((e*(p-1))%p) % 2)
    (size : N ≤ p*L)
    (lo : e*r*(p*L) ≤ q + e*r*N + e*r)
    (hi : q + e*r*N ≤ e*r*(p*L)) :
    ∃ b : ℕ, q ≤ e*r*(p*b) + e*r ∧ e*r*(p*b) ≤ q + e*r := by
  have pos : 0 < p := by omega
  have eq := Nat.div_add_mod N p
  obtain ⟨c, hc, c1, c2⟩ : ∃ c, c ≤ L ∧ N ≤ p*c ∧ p*c ≤ N + 1 := by
    have h : N / p ≤ L := by
      apply Nat.le_of_mul_le_mul_left _ pos
      omega
    rcases endpoints co big N same with h1 | h2
    · exact ⟨N/p, h, by omega, by omega⟩
    · have hne : N/p ≠ L := by
        intro he
        rw [he] at eq
        omega
      refine ⟨N/p+1, by omega, ?_, ?_⟩ <;> rw [Nat.mul_add, Nat.mul_one] <;> omega
  refine ⟨L-c, ?_⟩
  have split : e*r*(p*L) = e*r*(p*(L-c)) + e*r*(p*c) := by
    rw [← Nat.mul_add, ← Nat.mul_add, Nat.sub_add_cancel hc]
  have h1 := Nat.mul_le_mul_left (e*r) c1
  have h2 := Nat.mul_le_mul_left (e*r) c2
  rw [Nat.mul_add,Nat.mul_one] at h2
  omega

#print axioms tail
#print axioms sharp
#print axioms estimate
#print axioms endpoints
#print axioms tight
end FirstPrimes.TailParity
