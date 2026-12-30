import ShallowPowers
namespace FirstPrimes.Shallow

lemma all_even {p : ℕ} (hp : p ≥ 17) (odd : p%2=1) (e : probes p)
    (i : ℕ) (hi : 2 ≤ i) (lt : 2^i<p) : total p i%2=0 := by
  have ad : admissible p (2^i) := by
    by_cases a : i=2
    · have hp' : 19≤p := by have := initial hp odd e; omega
      subst i
      exact ⟨small (by decide) (by norm_num; omega), small (by decide) (by norm_num; omega),
        small (by decide) (by norm_num; omega)⟩
    apply valid hp _ (by omega) lt
    exact (initial hp odd e).imp And.left And.left
  have t := e i (by omega) lt ad
  simpa [show i≠1 by omega] using t

lemma propagate {p c : ℕ} (hp : p ≥ 17) (odd : p%2=1) (e : probes p)
    (start : 16 * fold p 3 + 1=c*p) (K : ℕ) (hk : K ≥ 2) (lt : 2^K<p) :
    4*2^K * fold p (K+1) +1=c*p := by
  induction K, hk using Nat.le_induction with
  | base => exact start
  | succ K hk ih =>
    have less := Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self K)
    have vl : 2^K<p := less.trans lt
    have a := all_even hp odd e K hk vl
    have b := all_even hp odd e (K+1) (by omega) lt
    rw [total] at b
    have f : fold p (K+1)%2=0 := by omega
    have h : 2*fold p (K+1+1)=fold p (K+1) := by rw [fold,half,if_pos f]; omega
    rw [pow_succ, mul_assoc 4, mul_assoc, ← mul_assoc (2^K),mul_assoc (2^K),h,← mul_assoc]
    exact ih vl

lemma bounds {M p x c : ℕ} (lo : M<p) (hi : p<2*M) (hc : c=5 ∨ c=7)
    (eq : 4*M*x+1=c*p) : x=2 ∨ (c=7 ∧ x=3) := by
  have hx : 2≤x := by
    by_contra! h
    have t := Nat.mul_le_mul_left (4*M) (show x≤1 by omega)
    rcases hc with a|a <;> subst c <;> omega
  rcases hc with a|a <;> subst c
  · by_contra! h
    have t := Nat.mul_le_mul_left (4*M) (show 3≤x by omega)
    omega
  by_contra! h
  have t := Nat.mul_le_mul_left (4*M) (show 4≤x by omega)
  omega

theorem last_power {p K : ℕ} (hp : p ≥ 17) (prime : p.Prime) (lo : 2^K<p)
    (hi : p<2*2^K) (e : probes p) :
    7*p=12*2^K+1 ∧ fold p (K+1)=3 ∧ total p (K+1)%2=1 := by
  have odd := prime.eq_two_or_odd.resolve_left (by omega)
  have hk : 4≤K := by
    by_contra! h
    have t := Nat.pow_le_pow_right (by decide : 2>0) (show K≤3 by omega)
    norm_num at t
    omega
  have H : ∃ c, (c=5 ∨ c=7) ∧ 4*2^K*fold p (K+1)+1=c*p := by
    rcases initial hp odd e with a|a
    · exact ⟨7,Or.inr rfl,propagate hp odd e a.2 K (by omega) lo⟩
    · exact ⟨5,Or.inl rfl,propagate hp odd e a.2 K (by omega) lo⟩
  obtain ⟨c,hc,eq⟩ := H
  rcases bounds lo hi hc eq with a|⟨rfl,a⟩
  · rw [a] at eq
    rcases hc with rfl|rfl
    · exact (no_five prime hk (by omega)).elim
    have t := mod_cycle 7 3 K (by decide) (by decide)
    have z : K%3=0 ∨ K%3=1 ∨ K%3=2 := by omega
    rcases z with b|b|b <;> rw [b] at t <;> norm_num at t <;> omega
  rw [a] at eq
  have t := all_even hp odd e K (by omega) lo
  rw [total]
  omega

lemma final_clear {p m : ℕ} (hp : p≥17) (h : 7*p=6*m+1) : admissible p m := by
  have test (x t : ℕ) (eq : 6*x+t=p*(t*7)) (ht : 1≤t) (ht' : t≤4) : clearAt p x := by
    intro j
    constructor
    · intro E
      have : p ∣ t+6 := by
        have a : 6*j ≤ t*7 := by
          by_contra! e
          have u := Nat.mul_lt_mul_of_pos_left e (show 0<p by omega)
          rw [E] at eq
          nlinarith
        refine ⟨t*7-6*j,?_⟩
        rw [Nat.mul_sub]
        rw [E] at eq
        have u : p*(t*7)=p*(6*j)+(t+6) := by nlinarith
        omega
      have := Nat.le_of_dvd (by omega) this; omega
    · intro E
      have : p ∣ 6-t := by
        refine ⟨6*j-t*7,?_⟩
        rw [Nat.mul_sub]
        have u : p*(6*j)+t=p*(t*7)+6 := by nlinarith
        omega
      have := Nat.le_of_dvd (by omega) this; omega
  exact ⟨test _ 1 (by omega) (by decide) (by decide),
    test _ 2 (by omega) (by decide) (by decide), test _ 4 (by omega) (by decide) (by decide)⟩

theorem final_probe {p K : ℕ} (hp : p ≥ 17) (prime : p.Prime) (lo : 2^K<p)
    (hi : p<2*2^K) (e : probes p) :
    7*p=6*2^(K+1)+1 ∧ 6≤K+1 ∧ (K+1)%3=0 ∧ admissible p (2^(K+1)) ∧
    total p (K+1)%2=1 := by
  obtain ⟨a,_,b⟩ := last_power hp prime lo hi e
  have h : 7*p=6*2^(K+1)+1 := by rw [pow_succ]; omega
  have t := mod_cycle 7 3 (K+1) (by decide) (by decide)
  have k : (K+1)%3=0 := by
    have z : (K+1)%3=0 ∨ (K+1)%3=1 ∨ (K+1)%3=2 := by omega
    rcases z with c|c|c <;> rw [c] at t <;> norm_num at t <;> omega
  refine ⟨h,?_,k,final_clear hp h,b⟩
  by_contra! c
  have d := Nat.pow_le_pow_right (by decide : 2>0) (show K+1≤3 by omega)
  norm_num at d
  omega
end FirstPrimes.Shallow
