import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Old and new primes of a cyclotomic value, for the height arguments.

Work with the ratio in the local ring at the prime. Valuations are encoded
by membership in ideal powers. We prove that a hit at a prime dividing the
index has valuation exactly one if the residue characteristic is odd and
unramified. Away from the index we identify the full valuation, even at
ramified primes. The arguments also work in the unlocalized ring for
arguments integral there, using maximality for cancellation. -/

namespace FirstPrimes.CyclotomicValuation
open Polynomial Finset

variable {R : Type*} [CommRing R] {p n : ℕ} {I : Ideal R} {x : R}

/-- The first-order term of the geometric sum is a multiple of p
when p is odd. Here x may be any lift of one modulo I. -/
theorem geom_mod_sq (ho : Odd p) (hp : (p : R) ∈ I) (hx : x - 1 ∈ I) :
    (∑ i ∈ range p, x ^ i) - (p : R) ∈ I ^ 2 := by
  let f := Ideal.Quotient.mk (I ^ 2)
  let y := f (x - 1)
  have h2 : y ^ 2 = 0 := by
    rw [show y = f (x - 1) from rfl, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx 2)
  have hpy : (p : R ⧸ I ^ 2) * y = 0 := by
    rw [show y = f (x - 1) from rfl, ← map_natCast f, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [sq]; exact Ideal.mul_mem_mul hp hx)
  have linear (i : ℕ) : f x ^ i = i * y + 1 := by
    have h : f x = y + 1 := by simp [y]
    rw [h]
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ (y+1) i, ih, Nat.cast_succ]
      calc
        _ = i * y ^ 2 + ((i : R ⧸ I ^ 2) + 1) * y + 1 := by ring
        _ = _ := by rw [h2, mul_zero, zero_add]
  have hd : p ∣ ∑ i ∈ range p, i := by
    obtain ⟨k, hk⟩ := ho
    refine ⟨k, Nat.mul_right_cancel (by decide : 0 < 2) ?_⟩
    rw [sum_range_id_mul_two, mul_assoc, show p - 1 = k * 2 by omega]
  apply Ideal.Quotient.eq.mp
  change f _ = f _
  rw [map_sum, map_natCast]
  simp_rw [map_pow, linear]
  rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum]
  obtain ⟨k, hk⟩ := hd
  rw [hk, Nat.cast_mul, mul_comm (p : R ⧸ I ^ 2), mul_assoc, hpy]
  simp

variable [IsDomain R]

/-- Cancel X^(n/p)-1 in the polynomial ring before evaluating. -/
theorem divides_geometric (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) (u : R) :
    eval u (cyclotomic n R) ∣ ∑ i ∈ range p, (u ^ (n / p)) ^ i := by
  have hdp : n / p ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨p, (Nat.div_mul_cancel hd).symm⟩, Nat.div_lt_self hn hp.one_lt⟩
  have ne : (X ^ (n / p) - 1 : R[X]) ≠ 0 := by
    simpa using X_pow_sub_C_ne_zero (Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos) (1 : R)
  have dv : cyclotomic n R ∣ ∑ i ∈ range p, (X ^ (n / p) : R[X]) ^ i := by
    rw [← mul_dvd_mul_iff_left ne, mul_geom_sum, ← pow_mul, Nat.div_mul_cancel hd]
    exact X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd R hdp
  have mapped := (evalRingHom u).map_dvd dv
  change eval u (cyclotomic n R) ∣ eval u _ at mapped
  simpa only [eval_finset_sum, eval_pow, eval_X] using mapped

variable [hi : I.IsPrime]

omit [IsDomain R] [I.IsPrime] in
theorem hit_pow (hit : eval x (cyclotomic n R) ∈ I) :
    Ideal.Quotient.mk I x ^ n = 1 := by
  have dv := (evalRingHom x).map_dvd (cyclotomic.dvd_X_pow_sub_one n R)
  change eval x _ ∣ eval x _ at dv
  rw [eval_sub, eval_pow, eval_X, eval_one] at dv
  have e := Ideal.Quotient.eq.mpr (I.mem_of_dvd dv hit)
  rwa [map_pow, map_one] at e

omit [IsDomain R] in
theorem residue_char (hp : p.Prime) (hI : (p : R) ∈ I) : CharP (R ⧸ I) p := by
  rw [CharP.charP_iff_prime_eq_zero hp, ← map_natCast (Ideal.Quotient.mk I)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hI

/-- This includes all indices with repeated prime factors.
The condition that p is in I but not I² expresses unramifiedness. -/
theorem old_exact (hn : 0 < n) (hp : p.Prime) (ho : Odd p) (hd : p ∣ n)
    (hI : (p : R) ∈ I) (hu : (p : R) ∉ I ^ 2)
    (hit : eval x (cyclotomic n R) ∈ I) :
    x ^ (n / p) - 1 ∈ I ∧ eval x (cyclotomic n R) ∉ I ^ 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI := residue_char hp hI
  have old : x ^ (n / p) - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_pow]
    apply pow_eq_zero (n := p)
    rw [sub_pow_char, one_pow, ← pow_mul, Nat.div_mul_cancel hd, hit_pow hit, sub_self]
  refine ⟨old, fun h => hu ?_⟩
  have total := (I ^ 2).mem_of_dvd (divides_geometric hn hp hd x) h
  simpa using sub_mem total (geom_mod_sq ho hI old)

omit [IsDomain R] in
/-- Complete order criterion, valid even when p divides n.
The p-free part is m, and the exponent a can be zero. -/
theorem hit_iff_order {m a : ℕ} (hp : p.Prime) (hI : (p : R) ∈ I)
    (hm : ¬ p ∣ m) :
    eval x (cyclotomic (p ^ a * m) R) ∈ I ↔
      IsPrimitiveRoot (Ideal.Quotient.mk I x) m := by
  letI : Fact p.Prime := ⟨hp⟩
  letI := residue_char hp hI
  letI := NeZero.of_not_dvd (R ⧸ I) hm
  rw [← isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p := p) (k := a), IsRoot.def,
      ← map_cyclotomic (p ^ a * m) (Ideal.Quotient.mk I), eval_map, eval₂_at_apply,
      Ideal.Quotient.eq_zero_iff_mem]

omit [I.IsPrime] [IsDomain R] in
/-- A factor invertible modulo I can be cancelled modulo all powers of I. -/
theorem cancel_pow [hi : I.IsMaximal] {y : R} (hy : y ∉ I) (k : ℕ) :
    x * y ∈ I ^ k ↔ x ∈ I ^ k := by
  refine ⟨fun h => ?_, fun hx => (I ^ k).mul_mem_right y hx⟩
  obtain ⟨b, c, hc, e⟩ := hi.exists_inv hy
  induction k with
  | zero => simp [Ideal.one_eq_top]
  | succ k ih =>
    have h1 := ih (Ideal.pow_le_pow_right (Nat.le_succ _) h)
    have h2 : x * c ∈ I ^ (k + 1) := by
      rw [pow_succ]
      exact Ideal.mul_mem_mul h1 hc
    have h3 : b * (x*y) + x*c = x := by
      rw [show b * (x*y) = x * (b*y) by ring, ← mul_add, e, mul_one]
    exact h3 ▸ add_mem ((I ^ (k+1)).mul_mem_left b h) h2

omit [IsDomain R] in
/-- At a new hit, all remaining factors are units locally. -/
theorem new_cofactor (hn : 0 < n) (hp : p.Prime) (hI : (p : R) ∈ I)
    (hd : ¬ p ∣ n) (hit : eval x (cyclotomic n R) ∈ I) :
    IsPrimitiveRoot (Ideal.Quotient.mk I x) n ∧
    ∃ c : R, c ∉ I ∧ x ^ n - 1 = eval x (cyclotomic n R) * c := by
  have h0 := hit_iff_order (a := 0) (x := x) hp hI hd
  simp only [pow_zero, one_mul] at h0
  have ord := h0.mp hit
  have ex : ∏ d ∈ n.properDivisors, eval x (cyclotomic d R) ∉ I := by
    intro bad
    obtain ⟨d,hd,hitd⟩ := Ideal.IsPrime.prod_mem_iff.mp bad
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
    have dp := Nat.pos_of_dvd_of_pos dvd hn
    exact (not_le_of_gt lt) (Nat.le_of_dvd dp (ord.dvd_of_pow_eq_one d (hit_pow hitd)))
  have split := congrArg (eval x) (prod_cyclotomic_eq_X_pow_sub_one hn R)
  rw [eval_prod, ← Nat.cons_self_properDivisors hn.ne', prod_cons,
      eval_sub, eval_pow, eval_X, eval_one] at split
  exact ⟨ord, _, ex, split.symm⟩

omit [IsDomain R] [I.IsPrime] in
/-- At a prime not dividing the index, Phi_n(x) carries exactly the
valuation of x^n-1 when the reduced order is n. -/
theorem new_exact [I.IsMaximal] (hn : 0 < n) (hp : p.Prime) (hI : (p : R) ∈ I)
    (hd : ¬ p ∣ n) (hit : eval x (cyclotomic n R) ∈ I) :
    IsPrimitiveRoot (Ideal.Quotient.mk I x) n ∧
    ∀ k : ℕ, x ^ n - 1 ∈ I ^ k ↔ eval x (cyclotomic n R) ∈ I ^ k := by
  obtain ⟨ord, c, hc, eq⟩ := new_cofactor hn hp hI hd hit
  exact ⟨ord, fun k => by rw [eq, cancel_pow hc]⟩

omit [IsDomain R] in
theorem cast_mem (hp : p.Prime) (hI : (p : R) ∈ I) (z : ℤ) :
    (z : R) ∈ I ↔ (p : ℤ) ∣ z := by
  letI := residue_char hp hI
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_intCast, CharP.intCast_eq_zero_iff _ p]

/-- Two integers agreeing up to a local unit have the same rational
p-multiplicity. Stripping p on both sides avoids any need to compute
the ramification index. -/
theorem compare_integers (hp : p.Prime) (hI : (p : R) ∈ I)
    (hnz : (p : R) ≠ 0) {c d : R} (hc : c ∉ I) (hd : d ∉ I)
    {s t : ℤ} (eq : (s : R) * c = (t : R) * d) (k : ℕ) :
    (p : ℤ) ^ k ∣ s ↔ (p : ℤ) ^ k ∣ t := by
  induction k generalizing s t with
  | zero => simp
  | succ k ih =>
    have first : (p : ℤ) ∣ s ↔ (p : ℤ) ∣ t := by
      rw [← cast_mem hp hI, ← cast_mem hp hI]
      exact ⟨fun a => (hi.mem_or_mem (eq ▸ I.mul_mem_right c a)).resolve_right hd,
        fun b => (hi.mem_or_mem (eq.symm ▸ I.mul_mem_right d b)).resolve_right hc⟩
    by_cases hps : (p : ℤ) ∣ s
    · obtain ⟨u, hu⟩ := hps
      obtain ⟨v, hv⟩ := first.mp ⟨u, hu⟩
      rw [hu, hv, pow_succ', mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0),
          mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)]
      rw [hu, hv, Int.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc, mul_assoc] at eq
      exact ih (mul_left_cancel₀ hnz eq)
    · have hpt := mt first.mpr hps
      have div : (p : ℤ) ∣ (p : ℤ) ^ (k+1) := dvd_pow_self _ (by omega)
      exact iff_of_false (fun e => hps (div.trans e)) (fun e => hpt (div.trans e))

section Transfer
variable {α β : R} {B : ℤ} {U : ℕ → ℤ} {D : ℕ → R}

omit [IsDomain R] in
theorem hit_homogeneous (hp : p.Prime) (hI : (p : R) ∈ I) (hb : β ∉ I)
    (hB : (B : R) = β ^ n.totient * eval x (cyclotomic n R)) :
    (p : ℤ) ∣ B ↔ eval x (cyclotomic n R) ∈ I := by
  rw [← cast_mem hp hI, hB]
  exact ⟨fun a => (hi.mem_or_mem a).resolve_left
    (fun h => hb (hi.mem_of_pow_mem _ h)), fun e => I.mul_mem_left _ e⟩

omit [IsDomain R] in
/-- The denominator may vary with the index, allowing the two
normalizations at odd and even Lehmer indices. -/
theorem term_hit (hp : p.Prime) (hI : (p : R) ∈ I) (hb : β ∉ I) (hx : x * β = α)
    (hD : D n ∉ I) (hU : (U n : R) * D n = α ^ n - β ^ n) :
    (p : ℤ) ∣ U n ↔ Ideal.Quotient.mk I x ^ n = 1 := by
  have rel : (U n : R) * D n = (x ^ n - 1) * β ^ n := by
    rw [hU, ← hx, mul_pow, sub_mul, one_mul]
  rw [← cast_mem hp hI, ← map_pow, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
  exact ⟨fun a => (hi.mem_or_mem (rel ▸ I.mul_mem_right (D n) a)).resolve_right
    (fun h => hb (hi.mem_of_pow_mem _ h)),
    fun a => (hi.mem_or_mem (rel.symm ▸ I.mul_mem_right (β ^ n) a)).resolve_right hD⟩

omit [I.IsPrime] in
/-- A rational prime dividing the index occurs exactly once in B
and has already occurred by index n/p. -/
theorem old_integer [hi : I.IsMaximal] (hn : 0 < n) (hp : p.Prime) (ho : Odd p) (hd : p ∣ n)
    (hI : (p : R) ∈ I) (hu : (p : R) ∉ I ^ 2) (hb : β ∉ I) (hx : x * β = α)
    (hB : (B : R) = β ^ n.totient * eval x (cyclotomic n R))
    (hD : ∀ j, 0 < j → D j ∉ I)
    (hU : ∀ j, 0 < j → (U j : R) * D j = α ^ j - β ^ j)
    (hit : (p : ℤ) ∣ B) :
    (p : ℤ) ∣ U (n / p) ∧ ¬ (p : ℤ) ^ 2 ∣ B := by
  obtain ⟨old, sq⟩ := old_exact hn hp ho hd hI hu ((hit_homogeneous hp hI hb hB).mp hit)
  constructor
  · have pos := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    rw [term_hit hp hI hb hx (hD _ pos) (hU _ pos)]
    simpa using Ideal.Quotient.eq.mpr old
  · rintro ⟨z, hz⟩
    have hmem : (B : R) ∈ I ^ 2 := by
      rw [hz, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      exact (I ^ 2).mul_mem_right _ (Ideal.pow_mem_pow hI 2)
    rw [hB, mul_comm] at hmem
    exact sq ((cancel_pow (fun e => hb (hi.isPrime.mem_of_pow_mem _ e)) 2).mp hmem)

/-- New-prime branch. This does not require unramifiedness or oddness.
The inputs are the ratio, homogeneous cyclotomic factor, and Binet formulas. -/
theorem new_integer (hn : 0 < n) (hp : p.Prime) (hd : ¬ p ∣ n)
    (hI : (p : R) ∈ I) (hnz : (p : R) ≠ 0) (hb : β ∉ I) (hx : x * β = α)
    (hB : (B : R) = β ^ n.totient * eval x (cyclotomic n R))
    (hD : ∀ j, 0 < j → D j ∉ I)
    (hU : ∀ j, 0 < j → (U j : R) * D j = α ^ j - β ^ j)
    (hit : (p : ℤ) ∣ B) :
    (∀ j, 0 < j → ((p : ℤ) ∣ U j ↔ n ∣ j)) ∧
    (∀ k : ℕ, (p : ℤ) ^ k ∣ B ↔ (p : ℤ) ^ k ∣ U n) := by
  obtain ⟨ord, c, hc, rel⟩ := new_cofactor hn hp hI hd ((hit_homogeneous hp hI hb hB).mp hit)
  constructor
  · intro j hj
    rw [term_hit hp hI hb hx (hD _ hj) (hU _ hj)]
    exact ⟨ord.dvd_of_pow_eq_one j, by
      rintro ⟨m, rfl⟩
      rw [pow_mul, ord.pow_eq_one, one_pow]⟩
  · have hu : (U n : R) * D n = eval x (cyclotomic n R) * c * β ^ n := by
      rw [hU n hn, ← hx, mul_pow, ← rel, sub_mul, one_mul]
    have heq : (B : R) * (c * β ^ n) = (U n : R) * (D n * β ^ n.totient) := by
      rw [hB, ← mul_assoc (U n : R), hu]
      ring
    exact compare_integers hp hI hnz
      (hi.mul_notMem hc (fun e => hb (hi.mem_of_pow_mem n e)))
      (hi.mul_notMem (hD n hn) (fun e => hb (hi.mem_of_pow_mem n.totient e))) heq

end Transfer

#print axioms geom_mod_sq
#print axioms divides_geometric
#print axioms old_exact
#print axioms hit_iff_order
#print axioms new_exact
#print axioms old_integer
#print axioms new_integer
end FirstPrimes.CyclotomicValuation
