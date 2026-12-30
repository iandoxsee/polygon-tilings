import SupportReduction
import Mathlib.Data.Nat.Totient

/-! What a counterexample to eventuality must look like. All arithmetic
inputs about witnesses are explicit hypotheses. The recurrence convention
is C = -Q. -/
namespace FirstPrimes.IndexReduction
open FirstPrimes.Lucas

/-- The cofactor M is fixed here, the prime is allowed to move. -/
def MovingPrimes (P C : ℤ) : Prop :=
  ∀ M : ℕ, 0 < M → ∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime → Witness P C (M*p)

variable {P C : ℤ}

/-- The same conclusion holds with a common threshold for finitely many M. -/
private theorem bounded_cofactors (W : ℕ → ℕ → Prop)
    (h : ∀ M, 0 < M → ∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime → W M p) (K : ℕ) :
    ∃ B : ℕ, ∀ M, 0 < M → M ≤ K → ∀ p : ℕ, B < p → p.Prime → W M p := by
  induction K with
  | zero => exact ⟨0,fun _ _ _ => by omega⟩
  | succ K ih =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨B,hB⟩ := h (K+1) (by omega)
    refine ⟨max A B,?_⟩
    intro M hm hk p hp
    rcases Nat.eq_or_lt_of_le hk with e|l
    · subst M
      exact hB p ((le_max_right _ _).trans_lt hp)
    exact hA M hm (Nat.le_of_lt_succ l) p ((le_max_left _ _).trans_lt hp)

/-- One failing index, with its squarefree support i, largest prime p
and cofactor m after removing exactly one copy of p. -/
structure Failure (P C : ℤ) where
  n : ℕ
  i : ℕ
  p : ℕ
  m : ℕ
  large : 1 < n
  bad : ¬ Witness P C n
  support : i ∈ BadSupports P C
  divides : i ∣ n
  same : Supported n i
  prime : p.Prime
  top : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p
  factor : n = m*p

theorem Failure.p_le_i (x : Failure P C) : x.p ≤ x.i :=
  Nat.le_of_dvd (by have h := x.support.1; omega)
    (x.same _ x.prime ⟨x.m, by rw [x.factor,mul_comm]⟩)

theorem Failure.i_le_n (x : Failure P C) : x.i ≤ x.n :=
  Nat.le_of_dvd (by have h := x.large; omega) x.divides

theorem Failure.m_le_n (x : Failure P C) : x.m ≤ x.n :=
  x.factor.symm ▸ Nat.le_mul_of_pos_right x.m x.prime.pos

theorem Failure.m_pos (x : Failure P C) : 0 < x.m := by
  by_contra! h
  have h' := x.factor
  rw [Nat.eq_zero_of_le_zero h,zero_mul] at h'
  have := x.large
  omega

theorem failure_at {n : ℕ} (hn : 1 < n) (hbad : ¬ Witness P C n) :
    ∃ x : Failure P C, x.n = n := by
  obtain ⟨r,i,hr,hi,hf,hs,hri⟩ := split_index n hn
  have bad : i ∈ BadSupports P C := by
    refine ⟨hi,hf,r,hr,hs,?_⟩
    exact fun hw => hbad (hri.symm ▸ (witness_iff hr hi hs).mpr hw)
  have same : Supported n i := by
    intro q hq hd
    rw [hri] at hd
    exact (hq.dvd_mul.mp hd).elim (hs q hq) id
  let f := fun q : ℕ => q.Prime ∧ q ∣ n
  let p := Nat.findGreatest f n
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hpos : 0 < n := by omega
  have hp : f p := Nat.findGreatest_spec (Nat.le_of_dvd hpos hd) (show f q from ⟨hq,hd⟩)
  obtain ⟨m,hm⟩ := hp.2
  refine ⟨⟨n,i,p,m,hn,hbad,bad,⟨r,by rw [hri,mul_comm]⟩,same,hp.1,?_,by rw [hm,mul_comm]⟩,rfl⟩
  intro t ht hd
  exact Nat.le_findGreatest (Nat.le_of_dvd hpos hd) (show f t from ⟨ht,hd⟩)

/-- Every sufficiently late failure has a large largest prime. -/
theorem prime_escapes (fixed : FixedSupports P C) (K : ℕ) :
    ∃ B, ∀ x : Failure P C, B < x.n → K < x.p := by
  obtain ⟨B,hB⟩ := fixed K.factorial (Nat.factorial_pos K)
  refine ⟨B,?_⟩
  intro x hn
  by_contra! hk
  apply x.bad (hB _ hn ?_)
  intro q hq hd
  exact Nat.dvd_factorial hq.pos ((x.top _ hq hd).trans hk)

/-- Every sufficiently late failure has both p and n/p large at once. -/
theorem cofactor_escapes (fixed : FixedSupports P C) (moving : MovingPrimes P C) (K : ℕ) :
    ∃ B, ∀ x : Failure P C, B < x.n → K < x.p ∧ K < x.m := by
  obtain ⟨A,hA⟩ := bounded_cofactors (fun M p => Witness P C (M*p)) moving K
  obtain ⟨B,hB⟩ := prime_escapes fixed (max K A)
  refine ⟨B,?_⟩
  intro x hn
  have hp := hB x hn
  refine ⟨(le_max_left _ _).trans_lt hp,?_⟩
  by_contra! hm
  apply x.bad
  rw [x.factor]
  exact hA _ x.m_pos hm _ ((le_max_right _ _).trans_lt hp) x.prime

/-- Extract a sequence in which even the previous *whole index* lies below
the next largest prime and the next cofactor. -/
theorem escape_sequence (fixed : FixedSupports P C) (moving : MovingPrimes P C)
    (h : ¬ Tail P C) :
    ∃ s : ℕ → Failure P C, StrictMono (fun j => (s j).n) ∧
      StrictMono (fun j => (s j).i) ∧ StrictMono (fun j => (s j).p) ∧
      StrictMono (fun j => (s j).m) ∧
      ∀ j, (s j).n < (s (j+1)).p ∧ (s j).n < (s (j+1)).m := by
  unfold Tail at h
  push_neg at h
  have step : ∀ K : ℕ, ∃ x : Failure P C, K < x.p ∧ K < x.m := by
    intro K
    obtain ⟨B,hB⟩ := cofactor_escapes fixed moving K
    obtain ⟨n,hn,hbad⟩ := h (max B 1)
    obtain ⟨x,rfl⟩ := failure_at ((le_max_right _ _).trans_lt hn) hbad
    exact ⟨x,hB x ((le_max_left _ _).trans_lt hn)⟩
  choose f hf using step
  let s : ℕ → Failure P C := Nat.rec (f 0) (fun _ x => f x.n)
  have next : ∀ j, (s j).n < (s (j+1)).p ∧ (s j).n < (s (j+1)).m :=
    fun j => hf (s j).n
  refine ⟨s,strictMono_nat_of_lt_succ ?_,strictMono_nat_of_lt_succ ?_,
    strictMono_nat_of_lt_succ ?_,strictMono_nat_of_lt_succ ?_,next⟩
  · exact fun j => (next j).2.trans_le (s (j+1)).m_le_n
  · exact fun j => (s j).i_le_n.trans_lt ((next j).1.trans_le (s (j+1)).p_le_i)
  · exact fun j => ((s j).p_le_i.trans (s j).i_le_n).trans_lt (next j).1
  · exact fun j => (s j).m_le_n.trans_lt (next j).2

/-- Weak integer consequence of a real-root estimate with threshold
n / rad(n) ≥ C φ(rad(n)). This is a hypothesis, not a Padé proof. -/
def LargeRepeatTail (P C : ℤ) : Prop :=
  ∃ B D : ℕ, ∀ n i, B < n → NoRepeat i → i ∣ n → Supported n i →
    D*i^2 ≤ n → Witness P C n

/-- Reducing the multiplicity of a prime to one preserves divisibility
by a squarefree divisor. -/
theorem strip_squarefree {p i M a : ℕ} (hp : p.Prime) (hi : NoRepeat i)
    (hd : i ∣ M*p^(a+1)) : i ∣ M*p := by
  by_cases h : p ∣ i
  · obtain ⟨j,rfl⟩ := h
    have hj : ¬ p ∣ j := by
      intro h'
      exact hi _ hp (Nat.mul_dvd_mul (dvd_refl p) h')
    rw [pow_succ,← mul_assoc,mul_comm p j] at hd
    have hj' := (Nat.mul_dvd_mul_iff_right hp.pos).mp hd
    have hc := (hp.coprime_iff_not_dvd.mpr hj).symm.pow_right a
    rw [mul_comm p j]
    exact Nat.mul_dvd_mul_right (hc.dvd_of_dvd_mul_right hj') p
  have hc := (hp.coprime_iff_not_dvd.mpr h).symm.pow_right (a+1)
  exact dvd_mul_of_dvd_left (hc.dvd_of_dvd_mul_right hd) p

/-- A numerical cap on every repeated prime in a late failure.
The prime need not be the largest one. -/
theorem power_cap (repeatTail : LargeRepeatTail P C) :
    ∃ B D : ℕ, ∀ x : Failure P C, B < x.n →
      ∀ p M b : ℕ, p.Prime → x.n = M*p^(b+2) → p^b < D*M := by
  obtain ⟨B,D,hD⟩ := repeatTail
  refine ⟨B,D,?_⟩
  intro x hn p M b hp he
  by_contra! h
  apply x.bad
  apply hD _ _ hn x.support.2.1 x.divides x.same
  have hd : x.i ∣ M*p := strip_squarefree (a := b+1) hp x.support.2.1 (he ▸ x.divides)
  have hm : M ≠ 0 := by
    intro hzero
    rw [hzero,zero_mul] at he
    have := x.large
    omega
  calc
    D*x.i^2 ≤ D*(M*p)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hm) hp.pos) hd) _)
    _ = M*(D*M)*p^2 := by rw [mul_pow,pow_two,← mul_assoc,mul_left_comm D M]
    _ ≤ M*p^b*p^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = x.n := by rw [he,pow_add,mul_assoc]

/-- Except for a square, removing *all* copies of the largest prime
must still leave an arbitrarily large cofactor at late failures. -/
theorem stripped_escape (fixed : FixedSupports P C) (moving : MovingPrimes P C)
    (repeatTail : LargeRepeatTail P C) (K : ℕ) :
    ∃ B, ∀ x : Failure P C, B < x.n →
      K < x.p ∧ ∀ M a : ℕ, x.n = M*x.p^a → K < M ∨ a = 2 := by
  obtain ⟨A,D,hD⟩ := power_cap repeatTail
  obtain ⟨B,hB⟩ := cofactor_escapes fixed moving (max K (D*K))
  refine ⟨max A B,?_⟩
  intro x hx
  obtain ⟨hp,hm⟩ := hB x ((le_max_right _ _).trans_lt hx)
  have hkp := (le_max_left _ _).trans_lt hp
  refine ⟨hkp,?_⟩
  intro M a he
  match a with
  | 0 =>
    rw [pow_zero,mul_one] at he
    exact Or.inl (he ▸ hkp.trans_le (x.p_le_i.trans x.i_le_n))
  | 1 =>
    rw [pow_one] at he
    have eq := Nat.eq_of_mul_eq_mul_right x.prime.pos (x.factor.symm.trans he)
    exact Or.inl (eq ▸ ((le_max_left _ _).trans_lt hm))
  | 2 => exact Or.inr rfl
  | b+3 =>
    left
    by_contra! hk
    have hpow : x.p ≤ x.p^(b+1) := by
      simpa using Nat.pow_le_pow_right x.prime.pos (show 1 ≤ b+1 by omega)
    have bound := hD x ((le_max_left _ _).trans_lt hx) _ M (b+1) x.prime he
    exact (not_lt_of_ge ((hpow.trans_lt bound).le.trans (Nat.mul_le_mul_left D hk)))
      ((le_max_right _ _).trans_lt hp)

/-- Remove the full prime power. -/
theorem Failure.strip (x : Failure P C) :
    ∃ M a : ℕ, 0 < a ∧ ¬ x.p ∣ M ∧ x.n = M*x.p^a := by
  let f := fun b : ℕ => x.p^b ∣ x.n
  let a := Nat.findGreatest f x.n
  have hd : f 1 := by
    unfold f
    rw [pow_one,x.factor]
    exact Nat.dvd_mul_left _ _
  have hn := x.large
  have ha : 1 ≤ a := Nat.le_findGreatest hn.le hd
  have hf : f a := Nat.findGreatest_spec hn.le hd
  obtain ⟨M,hM⟩ := hf
  refine ⟨M,a,ha,?_,by rw [hM,mul_comm]⟩
  intro h
  have h' : f (a+1) := by
    unfold f
    rw [pow_succ,hM]
    exact Nat.mul_dvd_mul (dvd_refl _) h
  exact (Nat.not_succ_le_self a) (Nat.le_findGreatest
    (Nat.lt_of_pow_dvd_right (by omega) x.prime.two_le (show x.p^(a+1) ∣ x.n from h')).le h')

/-- A precise alternative for an infinite family. Either some fixed M
has failures at M*p² for arbitrarily large primes p, or the p-free part
and p are simultaneously arbitrarily large along failures. -/
theorem square_or_escape (fixed : FixedSupports P C) (moving : MovingPrimes P C)
    (repeatTail : LargeRepeatTail P C) (h : ¬ Tail P C) :
    (∃ M : ℕ, 0 < M ∧ ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ¬ Witness P C (M*p^2)) ∨
    (∀ K : ℕ, ∃ x : Failure P C, K < x.p ∧
      ∃ M a : ℕ, K < M ∧ 0 < a ∧ ¬ x.p ∣ M ∧ x.n = M*x.p^a) := by
  by_cases hsq : ∃ M : ℕ, 0 < M ∧ ∀ B : ℕ, ∃ p : ℕ,
      B < p ∧ p.Prime ∧ ¬ Witness P C (M*p^2)
  · exact Or.inl hsq
  push_neg at hsq
  right
  intro K
  obtain ⟨A,hA⟩ := bounded_cofactors (fun M p => Witness P C (M*p^2)) hsq K
  obtain ⟨B,hB⟩ := stripped_escape fixed moving repeatTail (max K A)
  unfold Tail at h
  push_neg at h
  obtain ⟨n,hn,hbad⟩ := h (max B 1)
  obtain ⟨x,rfl⟩ := failure_at ((le_max_right _ _).trans_lt hn) hbad
  obtain ⟨hp,hM⟩ := hB x ((le_max_left _ _).trans_lt hn)
  obtain ⟨M,a,ha,hnd,he⟩ := x.strip
  refine ⟨x,(le_max_left _ _).trans_lt hp,M,a,?_,ha,hnd,he⟩
  rcases hM M a he with hlarge | rfl
  · exact (le_max_left _ _).trans_lt hlarge
  by_contra! hsmall
  have hpos : 0 < M := Nat.pos_of_ne_zero (fun e => hnd (e ▸ dvd_zero _))
  apply x.bad
  rw [he]
  exact hA _ hpos hsmall _ ((le_max_right _ _).trans_lt hp) x.prime

/-- The analytic input at threshold one, written without division.
The witness condition is assumed only beyond a sequence-dependent bound. -/
def TotientTail (P C : ℤ) : Prop :=
  ∃ B : ℕ, ∀ n i t : ℕ, B < n → NoRepeat i → Supported n i →
    n = i*t → Nat.totient i ≤ t → Witness P C n

/-- u is the product of singleton primes, h the product of the repeated
primes and b the factor left after removing one or two copies respectively.
The conclusion holds for any decomposition with the displayed properties. -/
theorem singleton_bound (tail : TotientTail P C) :
    ∃ B, ∀ x : Failure P C, B < x.n →
      ∀ u h b : ℕ, u.Coprime h → x.i = u*h → x.n = x.i*(h*b) →
        h*b < Nat.totient u * Nat.totient h ∧ b < Nat.totient u ∧ 3 ≤ u := by
  obtain ⟨B,ht⟩ := tail
  refine ⟨B,?_⟩
  intro x hx u h b hc he hn
  have hpos : 0 < h*b := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at hn
    have := x.large
    omega
  have hb : 0 < b := Nat.pos_of_mul_pos_left hpos
  have hi : h*b < Nat.totient x.i := by
    by_contra! hi
    exact x.bad (ht _ _ _ hx x.support.2.1 x.same hn hi)
  rw [he, Nat.totient_mul hc] at hi
  have hlt : b < Nat.totient u := by
    apply lt_of_mul_lt_mul_left' (a := h)
    rw [mul_comm h (Nat.totient u)]
    exact hi.trans_le (Nat.mul_le_mul_left _ (Nat.totient_le h))
  refine ⟨hi,hlt,?_⟩
  by_contra! hu
  have hu' : u ≤ 2 := by omega
  interval_cases u <;> simp [Nat.totient_two] at hlt <;> omega

#print axioms singleton_bound
end FirstPrimes.IndexReduction
