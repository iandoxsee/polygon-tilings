import OrbitArithmetic
import FirstPrimes.LucasTarget

/-! The integer Möbius quotient from a divisor product and the final Lucas witness.
The sign convention on the second recurrence coefficient is that of FirstPrimes.
For X² − PX + Q, take D = −Q. -/

namespace FirstPrimes.OddOrbit
open FirstPrimes.Lucas FirstPrimes.CycloOrder

private def kept (m n : ℕ) : Finset ℕ :=
  (n.divisors.erase 1).filter (fun d => Nat.Coprime m (n/d))

private theorem mem_kept {m n d : ℕ} (hn : 0<n) :
    d ∈ kept m n ↔ d ≠ 1 ∧ d ∣ n ∧ Nat.Coprime m (n/d) := by
  simp [kept,Finset.mem_erase,Nat.mem_divisors,hn.ne',and_assoc]

private theorem peel {m p n : ℕ} (hn : 0<n) (hp : p.Prime) (hc : m.Coprime p)
    (A : ℕ → ℤ) :
    ∏ d ∈ kept m (p*n), A d =
      (∏ d ∈ kept m n, A d) * ∏ d ∈ kept (p*m) (p*n), A d := by
  have hpn := Nat.mul_pos hp.pos hn
  have next (d : ℕ) : d ∈ kept (p*m) (p*n) ↔ d ∈ kept m (p*n) ∧ ¬d ∣ n := by
    rw [mem_kept hpn,mem_kept hpn,Nat.coprime_mul_iff_left,hp.coprime_iff_not_dvd]
    by_cases hd : d ∣ p*n
    · rw [Nat.dvd_div_iff_mul_dvd hd, Nat.mul_comm d p,mul_dvd_mul_iff_left hp.ne_zero]
      tauto
    simp [hd]
  have prev (d : ℕ) : d ∈ kept m n ↔ d ∈ kept m (p*n) ∧ d ∣ n := by
    rw [mem_kept hn,mem_kept hpn]
    by_cases hd : d ∣ n
    · rw [Nat.mul_div_assoc p hd,Nat.coprime_mul_iff_right]
      simp [hd,dvd_mul_of_dvd_right hd p]; exact fun _ _ => hc
    simp [hd]
  have union : kept m (p*n) = kept m n ∪ kept (p*m) (p*n) := by
    ext d
    rw [Finset.mem_union,next,prev]
    tauto
  have disj : Disjoint (kept m n) (kept (p*m) (p*n)) := by
    apply Finset.disjoint_left.mpr
    intro d ha hb
    exact ((next d).mp hb).2 ((prev d).mp ha).2
  rw [union,Finset.prod_union disj]

private theorem paired {m : ℕ} (ps : List ℕ) (s : ℕ) (hs : 0<s)
    (hpr : ∀ p ∈ ps, Nat.Prime p) (hd : ps.Nodup) (hc : m.Coprime ps.prod)
    (A : ℕ → ℤ) (B : ℕ → ℤ × ℤ)
    (hB : ∀ j, 0<j → (B j).1 = (∏ d ∈ kept m (m*j), A d) * (B j).2)
    (hm : 0<m) :
    (ps.foldl pairStep B s).1 =
      (∏ d ∈ kept (ps.prod*m) (ps.prod*m*s), A d) * (ps.foldl pairStep B s).2 := by
  induction ps generalizing m B with
  | nil => simpa using hB s hs
  | cons p ps ih =>
    have hp := hpr _ List.mem_cons_self
    rw [List.prod_cons,Nat.coprime_mul_iff_right] at hc
    obtain ⟨hne,htail⟩ := List.nodup_cons.mp hd
    have cp : p.Coprime ps.prod := by
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_prod_iff).mp h
      have hqp := hpr q (List.mem_cons_of_mem _ hq)
      exact hne (((hqp.dvd_iff_eq hp.ne_one).mp hdiv) ▸ hq)
    have cm := Nat.coprime_mul_iff_left.mpr ⟨cp,hc.2⟩
    rw [List.foldl_cons,List.prod_cons,show p*ps.prod*m = ps.prod*(p*m) by ring]
    refine ih (fun q hq => hpr q (List.mem_cons_of_mem _ hq)) htail cm _ ?_ (Nat.mul_pos hp.pos hm)
    intro j hj
    change (B (p*j)).1 * (B j).2 =
      (∏ d ∈ kept (p*m) (p*m*j), A d) * ((B (p*j)).2 * (B j).1)
    rw [hB _ (Nat.mul_pos hp.pos hj),hB _ hj,
      show m*(p*j) = p*(m*j) by ring,peel (Nat.mul_pos hm hj) hp hc.1 A,Nat.mul_assoc p m j]
    ring


variable {P D : ℤ} {A : ℕ → ℤ} {n : ℕ}

/-- Möbius inversion for a list of distinct primes in any order. -/
theorem pair_from_factors (fac : Factors P D A) (hn : 1<n)
    (ps : List ℕ) (s : ℕ) (hprod : ps.prod * s = n)
    (hpr : ∀ p ∈ ps, Nat.Prime p) (hd : ps.Nodup)
    (hcov : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ ps) :
    (pair (U P D) ps s).1 = A n * (pair (U P D) ps s).2 := by
  have hs : 0<s := by
    by_contra! he
    rw [show s=0 by omega,mul_zero] at hprod
    omega
  have eq : kept ps.prod n = {n} := by
    ext d
    rw [mem_kept (by omega : 0<n),Finset.mem_singleton]
    constructor
    · rintro ⟨_,hdn,hc⟩
      have one : n/d = 1 := by
        by_contra hne
        obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
        have hp' := hcov p hp (hpd.trans (Nat.div_dvd_of_dvd hdn))
        exact hp.not_dvd_one (by
          have h1 := (hc.of_dvd_left (List.dvd_prod hp')).eq_one_of_dvd hpd
          exact h1 ▸ dvd_refl p)
      simpa [one] using Nat.mul_div_cancel' hdn
    · rintro rfl
      exact ⟨hn.ne',dvd_refl _,by rw [Nat.div_self (by omega : 0<d)]; simp⟩
  have he := paired (m := 1) ps s hs hpr hd (by simp) A (fun j => (U P D j,1)) (by
    intro j hj
    simp [kept,fac j hj]) (by decide)
  rw [mul_one,hprod,eq,Finset.prod_singleton] at he
  exact he

/-- q is the largest odd prime of n. If there are none choose q=1. -/
def LastOdd (q n : ℕ) :=
  (q = 1 ∨ (Nat.Prime q ∧ q%2 = 1 ∧ q ∣ n)) ∧
  ∀ p : ℕ, Nat.Prime p → p%2 = 1 → p ∣ n → p ≤ q

theorem witness_of_odd {p q : ℕ} (fac : Factors P D A)
    (hn : 1<n) (hu : U P D n ≠ 0) (cop : IsCoprime P D)
    (hq : LastOdd q n) (hp : p.Prime) (h2 : p ≠ 2) (hne : p ≠ q)
    (hodd : Odd ((A n).natAbs.factorization p)) :
    OddAt P D p n := by
  letI : Fact p.Prime := ⟨hp⟩
  have hd : (p:ℤ) ∣ A n := Int.natCast_dvd.mpr
    (Nat.dvd_of_factorization_pos (by obtain ⟨k,hk⟩ := hodd;omega))
  have ho : p%2 = 1 := hp.eq_two_or_odd.resolve_left h2
  have free : ¬p ∣ n := by
    intro bad
    have le := hq.2 p hp ho bad
    rcases hq.1 with e|⟨pp,po,pd⟩
    · have := hp.one_lt; omega
    exact hne (le_antisymm le (largest fac hn hu cop hd ho pp po pd))
  obtain ⟨hdisc,hrank⟩ := primitive fac hn hu cop hd free
  refine ⟨⟨hp,hdisc,(hrank n).mpr dvd_rfl,?_⟩,?_⟩
  · intro i hi lt hdiv
    exact lt.not_ge (Nat.le_of_dvd hi ((hrank i).mp hdiv))
  · apply (LucasTarget.exact_odd hp hu).mpr
    rwa [multiplicity fac hn hu cop hd free]


/-- A finite character certificate gives a strict Lucas witness. No parity
or real-root condition on the recurrence is needed. The assumptions include
the divisor product, a nonzero term and the actual local character rows. -/
theorem orbit_witness {X I : Type*} {q : ℕ} (fac : Factors P D A)
    (hn : 2<n) (hu : U P D n ≠ 0) (cop : IsCoprime P D)
    (hq : LastOdd q n)
    (ps : List ℕ) (s : ℕ) (hprod : ps.prod * s = n)
    (hpr : ∀ p ∈ ps, Nat.Prime p) (hd : ps.Nodup)
    (hcov : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ ps)
    {h : X → X} {f : X → Bool} (ho : OddPeriod h) (hf : ¬ Invariant h f)
    (T : ℕ → X → X) (tag : ℕ → X) (valid : ℕ → Prop)
    (hs : valid s)
    (hstep : ∀ p ∈ ps, ContainsStep h (T p))
    (htags : ∀ p ∈ ps, ∀ j, valid j → valid (p*j) ∧ tag (p*j) = T p (tag j))
    (rot : I → X → X) (l : I → ℕ) [∀ i, Fact (l i).Prime]
    (hl : ∀ i, l i % 8 = 1)
    (hrot : ∀ i, ∀ p ∈ ps, ∀ x, rot i (T p x) = T p (rot i x))
    (hcover : ∀ x, ∃ i, rot i (tag s) = x)
    (hrow : ∀ i, ∃ c b, ∀ j, valid j → legendreSym (l i) (U P D j) =
      sign (f (rot i (tag j))) * sign c * sign b ^ j)
    (hsplit : (∀ i, legendreSym (l i) q = 1) ∨
      ∃ i k, rot i = rot k ∧ legendreSym (l i) q ≠ legendreSym (l k) q) :
    ∃ p : ℕ, OddAt P D p n := by
  have hne : ps ≠ [] := by
    obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    intro e
    have hmem := hcov p hp hdiv
    simp [e] at hmem
  have hparity : Even s ∨ ∃ p ∈ ps, Odd p := by
    by_cases odd : ∃ p ∈ ps, Odd p
    · exact .inr odd
    have all2 (p : ℕ) (hv : p ∈ ps) : p=2 :=
      (hpr p hv).eq_two_or_odd.resolve_right (fun he => odd ⟨p,hv,Nat.odd_iff.mpr he⟩)
    have eq : ps=[2] := by
      cases ps with
      | nil => contradiction
      | cons p tail =>
        have hp := all2 _ List.mem_cons_self
        cases tail with
        | nil => rw [hp]
        | cons d rest =>
          have he := all2 d (by simp)
          exact False.elim ((List.nodup_cons.mp hd).1 (by simp [hp,he]))
    rw [eq,List.prod_cons,List.prod_nil,mul_one] at hprod
    obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd (by omega : s ≠ 1)
    have he := all2 p (hcov p hp (hprod ▸ dvd_mul_of_dvd_right hdiv 2))
    exact .inl (even_iff_two_dvd.mpr (he ▸ hdiv))
  have he := pair_from_factors fac (by omega : 1<n) ps s hprod hpr hd hcov
  obtain ⟨p,hp,h2,hpq,hod⟩ := odd_factor ho hf T tag valid s hs ps hne hparity
    hstep htags he rot l hl hrot hcover hrow hsplit
  exact ⟨p,witness_of_odd fac (by omega) hu cop hq hp h2 hpq hod⟩

end FirstPrimes.OddOrbit
