import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import FirstPrimes.Transfer

/-! Finite parts of the two-multiplier comparison. The remaining hypothesis
is a precise local-to-global sign equation under failure. No field trace,
Hilbert reciprocity, or relation of the angular parameter to the characteristic
roots is presumed to be formalized by this file.
Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with formalization. -/
namespace FirstPrimes.TwoMultipliers
open FirstPrimes.Lucas

section Dyadic
variable {H q D : ℕ} {R : Type} [CommRing R] [CharP R 2]

/-- Characteristic-two reduction of a sum over primitive exponents.
For the application f sends i to the i-th power of a primitive D-th root. -/
def ram [NeZero D] (f : ZMod D → R) (v : ZMod D) : R :=
  ∑ x : (ZMod D)ˣ, f (v * (x : ZMod D))

omit [CharP R 2] in
theorem ram_unit [NeZero D] (f : ZMod D → R) {v : ZMod D} (hv : IsUnit v) :
    ram f v = ram f 1 := by
  unfold ram
  simpa [hv.unit_spec] using Equiv.sum_comp (Equiv.mulLeft hv.unit)
    (fun x : (ZMod D)ˣ => f (x : ZMod D))

theorem ram_cancel [NeZero D] (f : ZMod D → R) (v u : ZMod D)
    (sq : u*u=1) (move : u≠1) (fixed : v*u=v) : ram f v = 0 := by
  let a : (ZMod D)ˣ := ⟨u,u,sq,sq⟩
  have ha : a*a=1 := Units.ext sq
  have na : a ≠ 1 := fun e => move (congrArg Units.val e)
  unfold ram
  refine Finset.sum_ninvolution (fun x => a*x) ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · intro x
    rw [Units.val_mul, ← mul_assoc, show a.val = u from rfl, fixed]
    exact CharTwo.add_self_eq_zero _
  · intro x _ e
    exact na (mul_right_cancel (e.trans (one_mul x).symm))
  · intro x
    conv_lhs => dsimp only
    rw [← mul_assoc, ha, one_mul]

theorem ram_minus [NeZero (H*q)] (f : ZMod (H*q) → R) (hc : H.Coprime q)
    (hl : 2 < H) (s : ℤ) (hs : (s : ZMod H) = 1) :
    ram f (1-(s : ZMod (H*q))) = 0 := by
  let e := ZMod.chineseRemainder hc
  let u := e.symm (-1,1)
  have ue : e u = (-1,1) := e.apply_symm_apply _
  have neq : (-1 : ZMod H) ≠ 1 := by
    intro eq
    have hz : (↑(2 : ℕ) : ZMod H) = 0 := by
      rw [Nat.cast_ofNat,show (2 : ZMod H)=1+1 by ring]
      simpa only [eq] using neg_add_cancel (1 : ZMod H)
    have dv := (CharP.cast_eq_zero_iff (ZMod H) H (2 : ℕ)).mp hz
    exact hl.not_ge (Nat.le_of_dvd (by decide) dv)
  refine ram_cancel f _ u ?_ ?_ ?_
  · apply e.injective
    rw [map_mul, ue, map_one]
    ext <;> simp
  · intro eq
    rw [eq, map_one] at ue
    exact neq (congrArg Prod.fst ue.symm)
  · apply e.injective
    rw [map_mul, ue, map_sub, map_one, map_intCast]
    ext <;> simp [hs]

theorem unit_prime_pow {z : ℤ} (hq : q.Prime) (nz : (z : ZMod q) ≠ 0)
    (b : ℕ) : IsUnit (z : ZMod (q^b)) := by
  have c : z.natAbs.Coprime q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    have hi : (q : ℤ) ∣ z := Int.natAbs_dvd_natAbs.mp (by simpa using h)
    exact nz ((ZMod.intCast_zmod_eq_zero_iff_dvd z q).mpr hi)
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (c.pow_right b)
  rw [Int.cast_natAbs] at hu
  rcases le_total 0 z with hz|hz
  · rwa [abs_of_nonneg hz] at hu
  · rw [abs_of_nonpos hz, Int.cast_neg] at hu
    simpa using hu.neg

theorem plus_unit (hc : H.Coprime q) (ho : Odd H) (hq : q.Prime)
    (s : ℤ) (hs : (s : ZMod H) = 1) (nz : (s : ZMod q) ≠ -1) (b : ℕ) :
    IsUnit (1 + (s : ZMod (H*q^b))) := by
  let e := ZMod.chineseRemainder (hc.pow_right b)
  have hu : IsUnit (e (1+(s : ZMod (H*q^b)))) := by
    rw [Prod.isUnit_iff, map_add, map_one, map_intCast]
    constructor
    · have oddunit := (ZMod.isUnit_iff_coprime 2 H).mpr (Nat.coprime_two_left.mpr ho)
      simpa [hs,one_add_one_eq_two] using oddunit
    · have n : ((1+s : ℤ) : ZMod q) ≠ 0 := by
        rw [Int.cast_add, Int.cast_one]
        intro h
        exact nz (eq_neg_of_add_eq_zero_right h)
      simpa using unit_prime_pow hq n b
  simpa using hu.map e.symm

/-- The primitive-root sums in the dyadic correction are constant for
every admissible multiplier, even at higher powers and for composite H. -/
theorem dyadic_sum (b : ℕ) [NeZero (H*q^b)] (f : ZMod (H*q^b) → R)
    (hc : H.Coprime q) (ho : Odd H) (hl : 2 < H) (hq : q.Prime)
    (s : ℤ) (hs : (s : ZMod H) = 1) (nz : (s : ZMod q) ≠ -1) :
    ram f (1-(s : ZMod (H*q^b))) + ram f (1+(s : ZMod (H*q^b))) = ram f 1 := by
  rw [ram_minus f (hc.pow_right b) hl s hs, zero_add,
    ram_unit f (plus_unit hc ho hq s hs nz b)]
end Dyadic

noncomputable section
open scoped Classical

/-- Membership in a closed prefix folded about zero, normalized to period one. -/
def inside (x a : ℝ) : Prop := ∃ n : ℤ, |x-n| ≤ a

/-- Negative r denotes the empty reference. -/
def refs (r : ℝ) := r < 0 ∨ 1/6 ≤ r

def word (δ r x : ℝ) : ℕ :=
  (if inside x (1/2-δ) then 1 else 0) + (if inside x r then 1 else 0)

def tail (D : ℕ) (δ : ℝ) : Finset ℕ :=
  (Finset.range (D/2+1)).filter fun j => j.Coprime D ∧ 1/2-δ < (j:ℝ)/D

def mixed (D : ℕ) (δ r : ℝ) (s : ℤ) : ℕ :=
  ∑ j ∈ tail D δ, word δ r (s*((j:ℝ)/D))

theorem fold_sixth {s : ℤ} (even : Even s) {x δ : ℝ}
    (lo : 1/2-δ < x) (hi : x ≤ 1/2) (small : |(s:ℝ)| *δ < 1/6) :
    inside (s*x) (1/6) := by
  obtain ⟨k,hk⟩ := even
  refine ⟨k, ?_⟩
  have hh : (s:ℝ)/2=(k:ℝ) := by rw [hk, Int.cast_add]; ring
  rw [show (s:ℝ)*x-(k:ℝ)=s*(x-1/2) by rw [← hh]; ring, abs_mul,
    abs_of_nonpos (sub_nonpos.mpr hi)]
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith : -(x-1/2) ≤ δ) (abs_nonneg _)) small.le

theorem word_locked {s : ℤ} (even : Even s) {x δ r : ℝ}
    (ref : refs r) (lo : 1/2-δ < x) (hi : x ≤ 1/2) (small : |(s:ℝ)| *δ < 1/6)
    (narrow : δ ≤ 1/3) :
    word δ r (s*x) = 1 + (if r < 0 then 0 else 1) := by
  obtain ⟨n,hn⟩ := fold_sixth even lo hi small
  have member : inside (s*x) (1/2-δ) := ⟨n, by linarith⟩
  unfold word
  rw [if_pos member]
  rcases ref with h|h
  · have out : ¬ inside (s*x) r := by
      rintro ⟨m,hm⟩
      exact h.not_ge ((abs_nonneg _).trans hm)
    rw [if_neg out, if_pos h]
  · have near : inside (s*x) r := ⟨n, hn.trans h⟩
    rw [if_pos near,if_neg (by linarith : ¬ r < 0)]

theorem mixed_locked {D : ℕ} (pos : 0 < D) {s : ℤ} (even : Even s) {δ r : ℝ}
    (ref : refs r) (small : |(s:ℝ)| *δ < 1/6) (narrow : δ ≤ 1/3) :
    mixed D δ r s = (tail D δ).card * (1 + (if r < 0 then 0 else 1)) := by
  unfold mixed
  rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl ?_
  intro j hj
  obtain ⟨jj,_,jl⟩ := Finset.mem_filter.mp hj
  have le : 2*j ≤ D := by have := Finset.mem_range.mp jj; omega
  have le' : 2*(j : ℝ) ≤ D := by exact_mod_cast le
  have hi : (j:ℝ)/D ≤ 1/2 := by
    apply (div_le_iff₀ (by exact_mod_cast pos : (0:ℝ)<D)).mpr
    linarith
  exact word_locked even ref jl hi small narrow

def angle (P Q : ℤ) : ℝ :=
  Real.arcsin (|(P:ℝ)| / (2*Real.sqrt (Q:ℝ))) / Real.pi

theorem angle_nonneg (P Q : ℤ) : 0 ≤ angle P Q :=
  div_nonneg (Real.arcsin_nonneg.mpr (div_nonneg (abs_nonneg _)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))) Real.pi_pos.le

abbrev K₂ := AlgebraicClosure (ZMod 2)

def reducedTrace (D : ℕ) [NeZero D] (ζ : K₂) (s : ℤ) : K₂ :=
  ram (fun i : ZMod D => ζ^i.val) (1-(s:ZMod D)) +
  ram (fun i : ZMod D => ζ^i.val) (1+(s:ZMod D))

def dyBit (Q : ℤ) (z : K₂) : ℕ := if Q%4 = 2 ∧ z ≠ 0 then 1 else 0

structure Admissible (H q : ℕ) (s : ℤ) : Prop where
  h : (s : ZMod H) = 1
  nq : (s : ZMod q) ≠ 0
  nm : (s : ZMod q) ≠ -1

/-- This is the outstanding arithmetic step. It spells out what the global
reciprocity calculation must supply for every failed index, without imposing
any angular bound or assuming variation of the counts. The cyclic-field
input ζ need not be primitive for the finite implication proved below. -/
def ReciprocityInput (P Q : ℤ) (H q : ℕ) [Fact q.Prime] [NeZero H] : Prop :=
  ∀ b : ℕ, 1 ≤ b → (¬ ∃ l, OddAt P (-Q) l (H*q^b)) →
    ∃ (r : ℝ) (ζ : K₂) (C : ℤ), refs r ∧
      ∀ s : ℤ, Admissible H q s →
        legendreSym q s = C * (-1 : ℤ)^(mixed (H*q^b) (angle P Q) r s +
            dyBit Q (reducedTrace (H*q^b) ζ s))

theorem all_powers {P Q : ℤ} {H q : ℕ} [Fact q.Prime] [NeZero H]
    (hc : H.Coprime q) (ho : Odd H) (hl : 2 < H)
    (arith : ReciprocityInput P Q H q)
    {s t : ℤ} (hs : Admissible H q s) (ht : Admissible H q t)
    (es : Even s) (et : Even t) (opp : legendreSym q s ≠ legendreSym q t)
    (small : max |(s:ℝ)| |(t:ℝ)| * angle P Q < 1/6) :
    ∀ b : ℕ, 1 ≤ b → ∃ l, OddAt P (-Q) l (H*q^b) := by
  intro b hb
  by_contra h
  obtain ⟨r,ζ,C,hr,law⟩ := arith b hb h
  have pos := NeZero.pos (H*q^b)
  have sm := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (le_max_left |(s:ℝ)| |(t:ℝ)|) (angle_nonneg P Q)) small
  have tm := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (le_max_right |(s:ℝ)| |(t:ℝ)|) (angle_nonneg P Q)) small
  have sn : s ≠ 0 := by
    intro he
    apply hs.nq
    rw [he,Int.cast_zero]
  have so : (1:ℝ) ≤ |(s:ℝ)| := by exact_mod_cast Int.one_le_abs sn
  have nar : angle P Q ≤ 1/3 := by
    have h' := mul_le_mul_of_nonneg_right so (angle_nonneg P Q)
    linarith
  have same : reducedTrace (H*q^b) ζ s = reducedTrace (H*q^b) ζ t := by
    unfold reducedTrace
    have hp : q.Prime := Fact.out
    rw [dyadic_sum b _ hc ho hl hp s hs.h hs.nm,
        dyadic_sum b _ hc ho hl hp t ht.h ht.nm]
  apply opp
  rw [law s hs, law t ht, same, mixed_locked pos es hr sm nar, mixed_locked pos et hr tm nar]

open Real in
theorem sin_mult_bound (x : ℝ) (n : ℕ) : |sin (n*x)| ≤ n*|sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul, sin_add]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul,abs_mul]
    apply add_le_add
    · exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih
    · exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

/- A convenient exact algebraic sufficient bound on the angle. -/
open Real in
theorem angle_bound {n : ℕ} {P Q : ℤ} (pos : 0 < n)
    (lo : ((n : ℝ)*|(P:ℝ)|)^2 < (Q:ℝ)) : n*angle P Q < 1/6 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast pos
  have hp := pi_pos
  let x := π / (6*n)
  have xp : 0 < x := div_pos hp (by positivity)
  have xl : x ≤ π/2 := by
    apply div_le_div_of_nonneg_left hp.le (by norm_num)
    have : (1:ℝ) ≤ n := by exact_mod_cast pos
    linarith
  have mul : (n:ℝ)*x = π/6 := by unfold x; field_simp
  have b := sin_mult_bound x n
  rw [mul,sin_pi_div_six,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi xp.le (by linarith))] at b
  have hq := lt_sqrt_of_sq_lt lo
  have sq : 0 < √(Q:ℝ) := lt_of_le_of_lt (by positivity) hq
  have a : arcsin (|(P:ℝ)|/(2*√(Q:ℝ))) < x := by
    apply (arcsin_lt_iff_lt_sin' ⟨by linarith,xl⟩).mpr
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < 2*√(Q:ℝ))).mpr
    apply lt_of_mul_lt_mul_left _ hn.le
    nlinarith [mul_le_mul_of_nonneg_right b sq.le]
  unfold angle
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ hp).mpr
  linarith [mul_lt_mul_of_pos_left a hn]
set_option maxRecDepth 16384 in
theorem prime46489 : Nat.Prime 46489 := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by decide, ?_⟩
  intro i lo hi
  have ht : ∀ j ∈ List.range 216, 2 ≤ j → ¬j ∣ 46489 := by decide +kernel
  exact ht i (List.mem_range.mpr (lt_of_le_of_lt hi (by rw [Nat.sqrt_lt]; decide))) lo
local instance : Fact (Nat.Prime 46489) := ⟨prime46489⟩
theorem compare46489 : legendreSym 46489 (-12) ≠ legendreSym 46489 (-38) := by
  intro h
  have eq := congrArg (fun z : ℤ => (z : ZMod 46489)) h
  dsimp only at eq
  rw [legendreSym.eq_pow, legendreSym.eq_pow] at eq
  rw [show 46489/2=4*(11*17*31+14) by decide] at eq
  simp only [pow_mul,pow_add] at eq
  revert eq
  decide +kernel

theorem sample {Q : ℤ} (large : 1444 < Q) (law : ReciprocityInput 1 Q 13 46489) :
    ∀ b : ℕ, 1 ≤ b → ∃ l, OddAt 1 (-Q) l (13*46489^b) := by
  apply all_powers (by decide) (by exact ⟨6,rfl⟩) (by decide) law
    (s := -12) (t := -38) (by constructor <;> decide) (by constructor <;> decide)
    (by exact ⟨-6,rfl⟩) (by exact ⟨-19,rfl⟩) compare46489
  rw [show max |((-12:ℤ):ℝ)| |((-38:ℤ):ℝ)| = ((38:ℕ):ℝ) by norm_num]
  apply angle_bound (by decide)
  norm_num
  exact_mod_cast large
#print axioms ram_unit
#print axioms ram_cancel
#print axioms ram_minus
#print axioms unit_prime_pow
#print axioms plus_unit
#print axioms dyadic_sum
#print axioms fold_sixth
#print axioms word_locked
#print axioms mixed_locked
#print axioms angle_nonneg
#print axioms all_powers
#print axioms sin_mult_bound
#print axioms angle_bound
#print axioms prime46489
#print axioms compare46489
#print axioms sample
end
end FirstPrimes.TwoMultipliers
