import TowerFrobenius

/-! A mixed-index transfer for Jacobi symbols of signed cyclotomic factors.
There is no restriction on the other factors in n. If the *term* U_n is
a unit at the test modulus, and p divides n, a test that repeats on
subscripts multiplied by p² passes unchanged from n to pn. -/

namespace FirstPrimes.TowerSigns
open FirstPrimes.Lucas FirstPrimes.CyclotomicValuation Finset
variable {P C : ℤ} {M d p n j : ℕ}

def layer (p n : ℕ) : Finset ℕ := (p*n).divisors \ n.divisors

theorem mem_layer (hp : p.Prime) (hn : 0<n) :
    j ∈ layer p n ↔ j ∣ p*n ∧ ¬ j ∣ n := by
  simp [layer,mem_sdiff,Nat.mem_divisors,hn.ne',hp.ne_zero]

theorem mem_layer_next (hp : p.Prime) (hn : 0<n) :
    p*j ∈ layer p (p*n) ↔ j ∈ layer p n := by
  rw [mem_layer hp (mul_pos hp.pos hn), mem_layer hp hn,
    Nat.mul_dvd_mul_iff_left hp.pos, Nat.mul_dvd_mul_iff_left hp.pos]

theorem layer_dvd (hp : p.Prime) (hn : 0<n) (h : j ∈ layer p n) : p ∣ j := by
  obtain ⟨h₁,h₂⟩ := (mem_layer hp hn).mp h
  by_contra bad
  exact h₂ ((hp.coprime_iff_not_dvd.mpr bad).symm.dvd_of_dvd_mul_left h₁)

/-- Divisors introduced in the next layer are exactly p times those of
this layer. -/
theorem next_product (hp : p.Prime) (hn : 0<n) (f : ℕ → ℤ) :
    ∏ j ∈ layer p n, f (p*j) = ∏ j ∈ layer p (p*n), f j := by
  apply prod_bij (fun j _ => p*j)
  · exact fun _ h => (mem_layer_next hp hn).mpr h
  · exact fun _ _ _ _ w => mul_left_cancel₀ hp.ne_zero w
  · intro j hj
    obtain ⟨k,rfl⟩ := layer_dvd hp (mul_pos hp.pos hn) hj
    exact ⟨k, (mem_layer_next hp hn).mp hj, rfl⟩
  · exact fun _ _ => rfl

theorem layer_step (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (hn : 0<n) :
    U P C (p*n) = (∏ j ∈ layer p n, signedPart P C j) * U P C n := by
  have sub := Nat.divisors_subset_of_dvd (mul_pos hp.pos hn).ne' (dvd_mul_left n p)
  have e : ((p*n).divisors.erase 1 \ n.divisors.erase 1) = layer p n := by
    ext j
    by_cases x : j=1
    · subst j
      simp [layer,hn.ne']
    · simp [layer,x]
  rw [signed_factors cp nz _ (mul_pos hp.pos hn), signed_factors cp nz _ hn,
    ← e, prod_sdiff (erase_subset_erase _ sub)]

theorem symbol_layer (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (hn : 0<n) (M : ℕ) :
    jacobiSym (U P C (p*n)) M =
    (∏ j ∈ layer p n, jacobiSym (signedPart P C j) M) * jacobiSym (U P C n) M := by
  rw [layer_step cp nz hp hn, jacobiSym.mul_left]
  congr 1
  induction layer p n using Finset.induction_on with
  | empty => simp [jacobiSym.one_left]
  | @insert a s h ih => rw [prod_insert h, prod_insert h, jacobiSym.mul_left, ih]

theorem lower_unit (u : jacobiSym (U P C n) M ≠ 0) (h : j ∣ n) :
    jacobiSym (U P C j) M ≠ 0 := by
  obtain ⟨k,hk⟩ := U_dvd_of_index_dvd P C h
  rw [hk, jacobiSym.mul_left] at u
  exact left_ne_zero_of_mul u

theorem same_product (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (hn : 0<n) (pos : 0<d) (hit : (M:ℤ) ∣ U P C d)
    (root : p^2 ≡ 1 [MOD 2*d]) (unit : jacobiSym (U P C (p*n)) M ≠ 0) :
    ∏ j ∈ layer p n, jacobiSym (signedPart P C (p*j)) M =
    ∏ j ∈ layer p n, jacobiSym (signedPart P C j) M := by
  have e : p*(p*n) ≡ n [MOD 2*d] := by
    rw [← mul_assoc,← sq]
    simpa only [one_mul] using root.mul_right n
  have eq := residue cp pos hit e
  have low := lower_unit unit (dvd_mul_left n p)
  rw [symbol_layer cp nz hp (mul_pos hp.pos hn) M] at eq
  rw [next_product hp hn (fun j => jacobiSym (signedPart P C j) M)]
  apply mul_right_cancel₀ unit
  rw [eq]
  have step := symbol_layer cp nz hp hn M
  let b := ∏ j ∈ layer p n, jacobiSym (signedPart P C j) M
  change jacobiSym (U P C n) M = b * jacobiSym (U P C (p*n)) M
  rw [step, ← mul_assoc]
  have sqb : b*b=1 := by
    rcases jacobiSym.trichotomy (U P C (p*n)) M with h|h|h
    · exact (unit h).elim
    all_goals
      rcases jacobiSym.trichotomy (U P C n) M with k|k|k
      · exact (low k).elim
      all_goals
        change jacobiSym (U P C (p*n)) M = b * jacobiSym (U P C n) M at step
        rw [h,k] at step
        nlinarith
  rw [sqb,one_mul]


theorem layer_top (hp : p.Prime) (hn : 0<n) :
    p*n ∈ layer p n := by
  have lt := lt_mul_of_one_lt_left hn hp.one_lt
  exact (mem_layer hp hn).mpr ⟨dvd_rfl,fun h => lt.not_ge (Nat.le_of_dvd hn h)⟩

theorem prepare_step (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (hn : 0<n) (pos : 0<d) (hit : (M:ℤ) ∣ U P C d)
    (root : p^2 ≡ 1 [MOD 2*d]) (unit : jacobiSym (U P C (p*n)) M ≠ 0) :
    jacobiSym (signedPart P C (p*(p*n))) M = jacobiSym (signedPart P C (p*n)) M := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have top := layer_top hp hn
    have all := same_product cp nz hp hn pos hit root unit
    have lower : ∏ j ∈ (layer p n).erase (p*n), jacobiSym (signedPart P C (p*j)) M =
        ∏ j ∈ (layer p n).erase (p*n), jacobiSym (signedPart P C j) M := by
      apply prod_congr rfl
      intro j hj
      obtain ⟨ne,mem⟩ := mem_erase.mp hj
      have dj := ((mem_layer hp hn).mp mem).1
      have pj := layer_dvd hp hn mem
      obtain ⟨t,rfl⟩ := pj
      have dt := (Nat.mul_dvd_mul_iff_left hp.pos).mp dj
      have pt := Nat.pos_of_dvd_of_pos dt hn
      have lt : t<n := lt_of_le_of_ne (Nat.le_of_dvd hn dt) (by intro e; exact ne (e ▸ rfl))
      exact ih t lt pt (lower_unit unit dj)
    rw [← mul_prod_erase _ _ top,← mul_prod_erase _ (fun j => jacobiSym (signedPart P C j) M)
        top, lower] at all
    rw [symbol_layer cp nz hp hn M,← mul_prod_erase _ _ top] at unit
    exact mul_right_cancel₀ (right_ne_zero_of_mul (left_ne_zero_of_mul unit)) all

theorem step (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hp : p.Prime) (hn : 0<n) (div : p ∣ n)
    (pos : 0<d) (hit : (M:ℤ) ∣ U P C d)
    (root : p^2 ≡ 1 [MOD 2*d]) (unit : jacobiSym (U P C n) M ≠ 0) :
    jacobiSym (U P C (p*n)) M ≠ 0 ∧
    jacobiSym (signedPart P C (p*n)) M = jacobiSym (signedPart P C n) M := by
  obtain ⟨m,rfl⟩ := div
  have hm : 0 < m := Nat.pos_of_mul_pos_left hn
  refine ⟨?_,prepare_step cp nz hp hm pos hit root unit⟩
  have e : p*(p*m) ≡ m [MOD 2*d] := by
    rw [← mul_assoc,← sq]
    simpa only [one_mul] using root.mul_right m
  rw [residue cp pos hit e]
  exact lower_unit unit (dvd_mul_left m p)

/-- Multiplicities and number of primes are arbitrary. The exponent of a
prime present at the base may grow freely under the local period condition. -/
theorem transfer (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 0<n) (pos : 0<d) (hit : (M:ℤ) ∣ U P C d) (unit : jacobiSym (U P C n) M ≠ 0)
    {z : ℕ} (hz : 0<z) (good : ∀ p : ℕ, p.Prime → p ∣ z → p ∣ n ∧ p^2 ≡ 1 [MOD 2*d]) :
    jacobiSym (U P C (z*n)) M ≠ 0 ∧
    jacobiSym (signedPart P C (z*n)) M = jacobiSym (signedPart P C n) M := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases one : z=1
    · simpa [one] using unit
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨w,rfl⟩ := dq
    have pw : 0<w := Nat.pos_of_mul_pos_left hz
    have lt := lt_mul_of_one_lt_left pw hq.one_lt
    obtain ⟨u,r⟩ := ih w lt pw (fun p hp h => good p hp (dvd_mul_of_dvd_right h _))
    obtain ⟨div,root⟩ := good q hq (dvd_mul_right q w)
    rw [Nat.mul_assoc]
    have e := step cp nz hq (mul_pos pw hn) (dvd_mul_of_dvd_right div _) pos hit root u
    exact ⟨e.1,e.2.trans r⟩


/-- This condition on the base alone excludes old primes throughout the
entire family. One may replace it by direct coprimality if available. -/
def NoReturn (n : ℕ) : Prop := ∀ r : ℕ, r.Prime → r ∣ n →
  ¬ n / r^n.factorization r ∣ r-1 ∧ ¬ n / r^n.factorization r ∣ r+1

theorem avoid_old (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1<n) (avoid : NoReturn n) {z : ℕ} (hz : 0<z)
    (supp : ∀ p : ℕ, p.Prime → p ∣ z → p ∣ n) :
    (signedPart P C (z*n)).natAbs.Coprime (z*n) := by
  have h : 1 < z*n := lt_of_lt_of_le hn (Nat.le_mul_of_pos_left n hz)
  apply Nat.coprime_of_dvd
  intro r hr hit index
  letI : Fact r.Prime := ⟨hr⟩
  have d : r ∣ n := (hr.dvd_mul.mp index).elim (supp r hr) id
  have small := Nat.ordCompl_dvd_ordCompl_of_dvd (dvd_mul_left n z) r
  have ord := (FirstPrimes.CycloOrder.order_test (signed_factors cp nz) h
    (nz _ (by omega)) cp (Int.natCast_dvd.mpr hit)).2
  exact ord.elim (fun e => (avoid r hr d).1 (small.trans e))
    (fun e => (avoid r hr d).2 (small.trans e))

/-- A negative symbol modulo 1 mod 4 rules out squares of either sign. -/
theorem test_witness (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1<n) (free : (signedPart P C n).natAbs.Coprime n)
    (hm : M%4=1) (test : jacobiSym (signedPart P C n) M = -1) :
    ∃ q : ℕ, OddAt P C q n := by
  rw [signed_square_iff cp nz hn, FirstPrimes.LucasTarget.remove,
    (free.pow_right _).gcd_eq_one, Nat.div_one]
  rintro ⟨y,e⟩
  have g : (signedPart P C n).natAbs = ((y:ℤ)^2).natAbs := by
    rw [Int.natAbs_pow,Int.natAbs_natCast,sq,e]
  rcases Int.natAbs_eq_natAbs_iff.mp g with w|w
  · rw [w, jacobiSym.pow_left] at test
    nlinarith [sq_nonneg (jacobiSym (y:ℤ) M)]
  · rw [w,← neg_one_mul,jacobiSym.mul_left,neg_one hm,one_mul,
      jacobiSym.pow_left] at test
    nlinarith [sq_nonneg (jacobiSym (y:ℤ) M)]

/-- One base-index computation certifies an unlimited set of repeat
exponents, with no coefficient parity or discriminant sign conditions. -/
theorem mixed (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (hn : 1<n) (avoid : NoReturn n)
    (pos : 0<d) (hit : (M:ℤ) ∣ U P C d) (unit : jacobiSym (U P C n) M ≠ 0)
    (hm : M%4=1) (test : jacobiSym (signedPart P C n) M = -1)
    {z : ℕ} (hz : 0<z) (good : ∀ p : ℕ, p.Prime → p ∣ z → p ∣ n ∧ p^2 ≡ 1 [MOD 2*d]) :
    ∃ q : ℕ, OddAt P C q (z*n) := by
  have free := avoid_old cp nz hn avoid hz (fun p hp h => (good p hp h).1)
  have e := transfer cp nz (by omega : 0<n) pos hit unit hz good
  exact test_witness cp nz (hn.trans_le (Nat.le_mul_of_pos_left n hz)) free hm (e.2.trans test)

/-- A product of two distinct primes has exactly two new divisor factors
over the lower prime. -/
theorem pair_formula (cp : IsCoprime P C) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    {q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    U P C (p*q) = signedPart P C (p*q) * U P C p * U P C q := by
  have np : ¬ p ∣ q := by
    intro x
    exact h ((Nat.dvd_prime hq).mp x |>.resolve_left hp.ne_one)
  have s : layer p q = {p*q,p} := by
    ext i
    simp only [mem_insert, mem_singleton]
    constructor
    · intro m
      have w := (mem_layer hp hq.pos).mp m
      obtain ⟨t,rfl⟩ := layer_dvd hp hq.pos m
      rcases (Nat.dvd_prime hq).mp ((Nat.mul_dvd_mul_iff_left hp.pos).mp w.1) with g|g
      · exact Or.inr (by rw [g,mul_one])
      · exact Or.inl (by rw [g])
    · rintro (rfl|rfl)
      · exact layer_top hp hq.pos
      · exact (mem_layer hp hq.pos).mpr ⟨dvd_mul_right _ _,np⟩
  have ne : p*q≠p := (lt_mul_of_one_lt_right hp.pos hq.one_lt).ne'
  have f : U P C p = signedPart P C p := by
    rw [signed_factors cp nz p hp.pos,hp.divisors, erase_insert
      (by simp [hp.ne_one.symm]),prod_singleton]
  rw [layer_step cp nz hp hq.pos, s, prod_pair ne, f]

#print axioms same_product
#print axioms step
#print axioms transfer
#print axioms avoid_old
#print axioms mixed
#print axioms pair_formula

end FirstPrimes.TowerSigns
