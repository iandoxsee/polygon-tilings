import OddOrbit
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Ring

/-!
# From Legendre symbols on a sequence to the exclusion of old square classes

A recursive pair stores the numerator and denominator of the Möbius quotient,
without division. Each step adds one distinct prime. Multiplying the two entries
gives the character of their quotient when both are units at a test prime.
The final theorem starts from the characters on the input sequence.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with
the mathematics, formalization and verification.
-/

namespace FirstPrimes.OddOrbit

universe u v
variable {X : Type u} {I : Type v}

/-- False represents a square unit, true a nonsquare unit. -/
def sign (b : Bool) : ℤ := if b then -1 else 1

theorem sign_ne (b : Bool) : sign b ≠ 0 := by cases b <;> decide

private theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> decide

private theorem sign_even (b : Bool) {n : ℕ} (hn : Even n) : sign b ^ n = 1 := by
  cases b
  · exact one_pow n
  · exact hn.neg_one_pow

/-- A quotient at pj divided by the quotient at j. No denominator is cancelled. -/
def pairStep (B : ℕ → ℤ × ℤ) (p j : ℕ) : ℤ × ℤ :=
  ((B (p*j)).1 * (B j).2, (B (p*j)).2 * (B j).1)

/-- With distinct primes ps and s = n / rad(n), the quotient in (1)
is obtained by taking the ratio of these two entries. -/
def pair (U : ℕ → ℤ) (ps : List ℕ) (s : ℕ) : ℤ × ℤ :=
  ps.foldl pairStep (fun j => (U j,1)) s

def entries (B : ℕ → ℤ × ℤ) (j : ℕ) : ℤ := (B j).1 * (B j).2

private theorem entries_step (B : ℕ → ℤ × ℤ) (p j : ℕ) :
    entries (pairStep B p) j = entries B j * entries B (p*j) := by
  unfold entries pairStep
  dsimp
  ring

private theorem sign_shift (b : Bool) (j p : ℕ) :
    sign b ^ j * sign b ^ (p*j) = sign (if p % 2 = 1 then false else b) ^ j := by
  split
  next h =>
    rw [← pow_add, show j + p*j = (p+1)*j by ring,
      sign_even b (((Nat.odd_iff.mpr h).add_one).mul_right j)]
    exact (one_pow j).symm
  next h =>
    have he : Even p := Nat.even_iff.mpr (by omega)
    rw [sign_even b (he.mul_right j), mul_one]

/-- The linear sign term persists through multiplication of the index by two,
but disappears at an odd step or on evaluation at an even stride. -/
private theorem step_symbols {l : ℕ} [Fact l.Prime] (rot : X → X)
    (T : ℕ → X → X) (tag : ℕ → X) (valid : ℕ → Prop)
    (s : ℕ) (hs : valid s) (ps : List ℕ)
    (htags : ∀ p ∈ ps, ∀ j, valid j → valid (p*j) ∧ tag (p*j) = T p (tag j))
    (hrot : ∀ p ∈ ps, ∀ x, rot (T p x) = T p (rot x))
    (B : ℕ → ℤ × ℤ) (f : X → Bool) (c b : Bool)
    (hinput : ∀ j, valid j → legendreSym l (entries B j) =
      sign (f (rot (tag j))) * sign c * sign b ^ j)
    (hconst : ps ≠ [] ∨ c = false)
    (hparity : Even s ∨ (∃ p ∈ ps, Odd p) ∨ b = false) :
    legendreSym l (entries (ps.foldl pairStep B) s) =
      sign ((ps.map T).foldl diff f (rot (tag s))) := by
  induction ps generalizing B f c b with
  | nil =>
    have hc := hconst.resolve_left (by simp)
    have hb : sign b ^ s = 1 := by
      rcases hparity with he|⟨p,hp,_⟩|hb
      · exact sign_even b he
      · simp at hp
      · subst b; exact one_pow s
    simp only [List.foldl_nil,List.map_nil,hinput s hs,hc,hb,show sign false = 1 by rfl,mul_one]
  | cons p ps ih =>
    have htag := htags p List.mem_cons_self
    have hcomm := hrot p List.mem_cons_self
    rw [List.foldl_cons,List.map_cons,List.foldl_cons]
    refine ih (fun a ha => htags a (List.mem_cons_of_mem p ha))
      (fun a ha => hrot a (List.mem_cons_of_mem p ha))
      _ _ false (if p % 2 = 1 then false else b) ?_ (.inr rfl) ?_
    · intro j hj
      obtain ⟨hvalid, ht⟩ := htag j hj
      rw [entries_step,legendreSym.mul,hinput j hj,hinput _ hvalid,ht,hcomm,
        diff,sign_xor,←sign_shift,show sign false = 1 by rfl]
      cases c <;> simp only [sign, Bool.false_eq_true, if_false, if_true] <;> ring
    · rcases hparity with he|hex|hb
      · exact .inl he
      · obtain ⟨d, hd, ho⟩ := hex
        rcases List.mem_cons.mp hd with rfl|tail
        · exact .inr (.inr (if_pos (Nat.odd_iff.mp ho)))
        · exact .inr (.inl ⟨d, tail, ho⟩)
      · exact .inr (.inr (by simp [hb]))

/-- The quotient input is an integer equality, not a modular cancellation.
A unit on the right of the character formula forces the denominator to be a unit. -/
theorem quotient_symbol {l : ℕ} [Fact l.Prime] {C : ℤ} {U : ℕ → ℤ}
    (rot : X → X) (T : ℕ → X → X) (tag : ℕ → X) (valid : ℕ → Prop)
    (s : ℕ) (hs : valid s) (ps : List ℕ)
    (htags : ∀ p ∈ ps, ∀ j, valid j → valid (p*j) ∧ tag (p*j) = T p (tag j))
    (hrot : ∀ p ∈ ps, ∀ x, rot (T p x) = T p (rot x))
    (f : X → Bool) (c b : Bool)
    (hinput : ∀ j, valid j → legendreSym l (U j) =
      sign (f (rot (tag j))) * sign c * sign b ^ j)
    (hne : ps ≠ []) (hparity : Even s ∨ ∃ p ∈ ps, Odd p)
    (hquot : (pair U ps s).1 = C * (pair U ps s).2) :
    legendreSym l C = sign ((ps.map T).foldl diff f (rot (tag s))) := by
  have h := step_symbols (l := l) rot T tag valid s hs ps htags hrot
    (fun j => (U j,1)) f c b (by simpa only [entries,mul_one] using hinput)
    (.inl hne) (hparity.imp_right Or.inl)
  change legendreSym l ((pair U ps s).1 * (pair U ps s).2) = _ at h
  rw [hquot,mul_assoc,←sq,legendreSym.mul] at h
  have hunit : ((pair U ps s).2 : ZMod l) ≠ 0 := by
    intro he
    have hz : legendreSym l ((pair U ps s).2^2) = 0 :=
      (legendreSym.eq_zero_iff _ _).mpr (by rw [Int.cast_pow, he, sq, zero_mul])
    rw [hz,mul_zero] at h
    exact sign_ne _ h.symm
  rwa [legendreSym.sq_one' l hunit,mul_one] at h

private theorem symbol_prod {l : ℕ} [Fact l.Prime] (t : Finset ℕ) (F : ℕ → ℕ) :
    legendreSym l (↑(∏ p ∈ t, p ^ F p : ℕ) : ℤ) =
      ∏ p ∈ t, legendreSym l (p:ℤ) ^ F p := by
  have hp (p n : ℕ) : legendreSym l ((p:ℤ)^n) = legendreSym l p ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,legendreSym.mul,ih]
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hn ih =>
    rw [Finset.prod_insert hn,Finset.prod_insert hn,Nat.cast_mul,Nat.cast_pow,
      legendreSym.mul, hp, ih]

/-- If every prime other than 2 and q occurs to even valuation in C,
a nonzero Legendre symbol at a prime congruent to 1 modulo 8 only sees q. -/
theorem one_possible_prime {l q : ℕ} [Fact l.Prime] {C : ℤ}
    (hl : l % 8 = 1) (hn : legendreSym l C ≠ 0)
    (hold : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ q → Even (C.natAbs.factorization p)) :
    legendreSym l C = legendreSym l q ^ C.natAbs.factorization q := by
  have hz : C.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by
    intro he; rw [he,legendreSym.at_zero] at hn; contradiction)
  have habs : legendreSym l C = legendreSym l (C.natAbs:ℤ) := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 C with hc|hc
    · rw [abs_of_nonneg hc]
    rw [abs_of_nonpos hc,← neg_one_mul C,legendreSym.mul,legendreSym.at_neg_one (by omega),
      ZMod.χ₄_nat_one_mod_four (by omega : l%4=1),one_mul]
  have hf : legendreSym l C =
      ∏ p ∈ C.natAbs.factorization.support, legendreSym l p ^ C.natAbs.factorization p := by
    rw [habs,← symbol_prod _ C.natAbs.factorization]
    exact congrArg (fun a : ℕ => legendreSym l a)
      (Nat.factorization_prod_pow_eq_self hz).symm
  rw [hf] at hn ⊢
  apply Finset.prod_eq_single q
  · intro p hmem hpq
    have hp := Finsupp.mem_support_iff.mp hmem
    have hprime : p.Prime := by
      by_contra bad
      exact hp ((Nat.factorization_eq_zero_iff _ _).mpr (.inl bad))
    by_cases h2 : p = 2
    · subst p
      rw [Nat.cast_ofNat,legendreSym.at_two (by omega),ZMod.χ₈_nat_mod_eight,hl]
      simp
    have hu : ((p:ℤ) : ZMod l) ≠ 0 := by
      intro he
      have hz' := Finset.prod_ne_zero_iff.mp hn p hmem
      rw [(legendreSym.eq_zero_iff _ _).mpr he,zero_pow hp] at hz'
      contradiction
    obtain ⟨k,hk⟩ := hold p hprime h2 hpq
    rw [hk,←two_mul,pow_mul,legendreSym.sq_one _ hu,one_pow]
  · intro hmem
    have he : C.natAbs.factorization q = 0 :=
      by_contra fun hn' => hmem (Finsupp.mem_support_iff.mpr hn')
    rw [he,pow_zero]

private theorem power_cases {l q : ℕ} [Fact l.Prime] {b : ℕ}
    (hn : legendreSym l q ^ b ≠ 0) :
    legendreSym l q ^ b = if b%2 = 1 then legendreSym l q else 1 := by
  by_cases h : b = 0
  · simp [h]
  have hu : ((q:ℤ) : ZMod l) ≠ 0 := by
    intro he
    rw [(legendreSym.eq_zero_iff _ _).mpr he, zero_pow h] at hn
    contradiction
  split
  next hb =>
    obtain ⟨k,hk⟩ := Nat.odd_iff.mpr hb
    rw [hk,pow_succ,pow_mul,legendreSym.sq_one _ hu,one_pow,one_mul]
  next hb =>
    obtain ⟨k,hk⟩ := (Nat.even_iff.mpr (by omega : b%2 = 0))
    rw [hk,←two_mul,pow_mul,legendreSym.sq_one _ hu,one_pow]


/-- The output of the replicated tests. Even for negative C and even n,
one prime distinct from 2 and q must occur to odd valuation.
Here q may also be 1 if no odd index prime needs to be excluded. -/
theorem odd_factor {q : ℕ} {C : ℤ} {U : ℕ → ℤ}
    {h : X → X} {f : X → Bool} (ho : OddPeriod h) (hf : ¬ Invariant h f)
    (T : ℕ → X → X) (tag : ℕ → X) (valid : ℕ → Prop)
    (s : ℕ) (hs : valid s) (ps : List ℕ)
    (hne : ps ≠ []) (hparity : Even s ∨ ∃ p ∈ ps, Odd p)
    (hstep : ∀ p ∈ ps, ContainsStep h (T p))
    (htags : ∀ p ∈ ps, ∀ j, valid j → valid (p*j) ∧ tag (p*j) = T p (tag j))
    (hquot : (pair U ps s).1 = C * (pair U ps s).2)
    (rot : I → X → X) (l : I → ℕ) [∀ i, Fact (l i).Prime]
    (hl : ∀ i, l i % 8 = 1)
    (hrot : ∀ i, ∀ p ∈ ps, ∀ x, rot i (T p x) = T p (rot i x))
    (hcover : ∀ x, ∃ i, rot i (tag s) = x)
    (hrow : ∀ i, ∃ c b, ∀ j, valid j → legendreSym (l i) (U j) =
      sign (f (rot i (tag j))) * sign c * sign b ^ j)
    (hsplit : (∀ i, legendreSym (l i) q = 1) ∨
      ∃ i k, rot i = rot k ∧ legendreSym (l i) q ≠ legendreSym (l k) q) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ Odd (C.natAbs.factorization p) := by
  have H (i : I) : legendreSym (l i) C =
      sign ((ps.map T).foldl diff f (rot i (tag s))) := by
    obtain ⟨c,b,hinput⟩ := hrow i
    exact quotient_symbol (rot i) T tag valid s hs ps htags (hrot i)
      f c b hinput hne hparity hquot
  have Hne (i : I) : legendreSym (l i) C ≠ 0 := by rw [H i]; exact sign_ne _
  obtain ⟨x,hx⟩ := exists_true ho hf (ps.map T) (by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact hstep p hp)
  obtain ⟨i,hi⟩ := hcover x
  have neg : legendreSym (l i) C = -1 := by rw [H i,hi,hx]; rfl
  by_contra bad
  have hold (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hq : p ≠ q) :
      Even (C.natAbs.factorization p) :=
    Nat.not_odd_iff_even.mp (fun he => bad ⟨p,hp,h2,hq,he⟩)
  have form (j : I) : legendreSym (l j) C =
      if C.natAbs.factorization q % 2 = 1 then legendreSym (l j) q else 1 := by
    have he := one_possible_prime (hl j) (Hne j) hold
    exact he.trans (power_cases (he ▸ Hne j))
  by_cases odd : C.natAbs.factorization q % 2 = 1
  · have eq (j : I) : legendreSym (l j) C = legendreSym (l j) q :=
      (form j).trans (if_pos odd)
    rcases hsplit with all | ⟨j,k,hrot',hne'⟩
    · rw [eq i,all i] at neg; contradiction
    · apply hne'
      rw [← eq j,← eq k,H j,H k,hrot']
  · rw [form i,if_neg odd] at neg; contradiction

end FirstPrimes.OddOrbit
