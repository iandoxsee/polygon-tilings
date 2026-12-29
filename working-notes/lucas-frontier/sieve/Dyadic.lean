import PrefixTranspose
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Inverse dyadic multipliers separate all distinct lower-third prefixes.
The same permutation argument then rules out a period of four for the third. -/
namespace FirstPrimes.Dyadic
open Finset PrefixTranspose
variable {p D u v j z : ℕ}

/-- Positions are ordinary integers, even for composite moduli. -/
def pattern (p D j : ℕ) : ZMod 2 :=
  middle D ((-((p : ZMod D)⁻¹) * (j : ZMod D)).val)

theorem middle_neg {n : ℕ} [NeZero n] (x : ZMod n) :
    middle n (-x).val = middle n x.val := by
  by_cases h : x = 0
  · simp [h]
  haveI : NeZero x := ⟨h⟩
  have := x.val_lt
  rw [ZMod.val_neg_of_ne_zero]
  unfold middle
  split_ifs <;> first | rfl | omega

theorem no_three (i : ℕ) : ¬3 ∣ 2^i := by
  intro h
  have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h
  omega

/-- For 3j < p the lifting error is too small to cross either boundary. -/
theorem transfer [NeZero D] (hp : p.Coprime D) (hD : ¬3 ∣ D)
    (hj : 3*j < p) (hz : z < p) (hzj : D*z % p = j) :
    middle p z = pattern p D j := by
  have h0 : 0 < D := Nat.pos_of_ne_zero (NeZero.ne _)
  let t := D*z / p
  have eq : j + p*t = D*z := by
    simpa only [hzj] using Nat.mod_add_div (D*z) p
  have ht : t < D := by
    apply (Nat.div_lt_iff_lt_mul (by omega : p > 0)).mpr
    exact Nat.mul_lt_mul_of_pos_left hz h0
  have e : (j : ZMod D) + (p : ZMod D)*t = 0 := by
    rw [← Nat.cast_mul, ← Nat.cast_add, eq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have rep : -((p : ZMod D)⁻¹) * j = (t : ZMod D) := by
    rw [eq_neg_of_add_eq_zero_left e, neg_mul_neg, ← mul_assoc, mul_comm _ (p : ZMod D),
        ZMod.coe_mul_inv_eq_one p hp, one_mul]
  have low : p < 3*z ↔ D < 3*t := by
    constructor
    · intro hz'
      by_contra! bad
      have lt : 3*t + 1 ≤ D := by omega
      have bound := Nat.mul_le_mul_left p lt
      nlinarith only [eq, hj, bound, Nat.mul_lt_mul_of_pos_left hz' h0]
    · intro gt
      by_contra! bad
      nlinarith only [eq, Nat.zero_le j, Nat.mul_le_mul_left D bad,
        Nat.mul_lt_mul_of_pos_left gt (by omega : p > 0)]
  have high : 3*z < 2*p ↔ 3*t < 2*D := by
    constructor
    · intro hz'
      by_contra! bad
      nlinarith only [eq, Nat.zero_le j, Nat.mul_le_mul_left p bad,
        Nat.mul_lt_mul_of_pos_left hz' h0]
    · intro gt
      by_contra! bad
      have bound := Nat.mul_le_mul_left p gt
      nlinarith only [eq, hj, bound, Nat.mul_le_mul_left D bad]
  unfold pattern
  rw [rep, ZMod.val_natCast_of_lt ht]
  unfold middle
  simp only [low, high]

theorem pattern_symm [NeZero D] (hm : D ∣ u+v) :
    pattern p D u = pattern p D v := by
  have h : (u : ZMod D) + v = 0 := by
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact hm
  unfold pattern
  rw [eq_neg_of_add_eq_zero_left h, mul_neg, middle_neg]

theorem pattern_center [NeZero D] (hp : p.Coprime D)
    {c m : ℕ} (hm : Odd m) (hc : 2*c = D*m) : pattern p D c = 1 := by
  have h0 : 0 < D := Nat.pos_of_ne_zero (NeZero.ne _)
  have nz : (c : ZMod D) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    rintro ⟨x, ex⟩
    have he : D * (2*x) = D*m := by rw [← hc, ex]; ring
    have := Nat.eq_of_mul_eq_mul_left h0 he
    rw [Nat.odd_iff] at hm
    omega
  let w := -((p : ZMod D)⁻¹) * c
  have hw : w ≠ 0 := by
    intro he
    apply nz
    have e : -(p : ZMod D)*w = c := by
      unfold w
      rw [← mul_assoc, neg_mul_neg, ZMod.coe_mul_inv_eq_one p hp, one_mul]
    rw [← e, he, mul_zero]
  haveI : NeZero w := ⟨hw⟩
  have he : (c : ZMod D) + c = 0 := by
    rw [← Nat.cast_add, ← two_mul, hc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have eh : w + w = 0 := by unfold w; rw [← mul_add, he, mul_zero]
  have ee := ZMod.val_neg_of_ne_zero w
  rw [← eq_neg_of_add_eq_zero_left eh] at ee
  change middle D w.val = 1
  unfold middle
  exact if_pos (by omega)

theorem pattern_interval [NeZero D] (hp : p.Coprime D) {m : ℕ}
    (hu : u < v) (hm : Odd m) (he : u + v + 1 = D*m) (heven : 2 ∣ u + v + 1) :
    ∑ j ∈ Ico (u+1) (v+1), pattern p D j = 1 := by
  let c := (u + v + 1) / 2
  have hc : 2*c = u + v + 1 := by unfold c; omega
  have mem : c ∈ Ico (u+1) (v+1) := by rw [mem_Ico]; omega
  rw [← sum_erase_add _ _ mem, pattern_center hp hm (hc.trans he)]
  suffices (∑ j ∈ (Ico (u+1) (v+1)).erase c, pattern p D j) = 0 by rw [this, zero_add]
  apply sum_involution (fun j _ => u+v+1-j)
  · intro j hj
    simp only [mem_erase, mem_Ico] at hj
    have dv : D ∣ j + (u+v+1-j) := by
      rw [show j + (u+v+1-j) = u+v+1 by omega, he]
      exact Nat.dvd_mul_right D m
    rw [← pattern_symm (p := p) dv]
    have aux : ∀ x : ZMod 2, x+x=0 := by decide
    exact aux _
  · intro j hj _
    simp only [mem_erase, mem_Ico] at hj
    omega
  · intro j hj
    simp only [mem_erase, mem_Ico] at hj ⊢
    omega
  · intro j hj
    simp only [mem_erase, mem_Ico] at hj
    omega

theorem pattern_period (p : ℕ) {N : ℕ} (h : D ∣ N) (x : ℕ) :
    pattern p D (N+x) = pattern p D x := by
  have e : (N : ZMod D) = 0 := by rw [ZMod.natCast_eq_zero_iff]; exact h
  unfold pattern
  rw [Nat.cast_add, e, zero_add]

theorem period_sum [NeZero D] (hp : p.Coprime D) {m N : ℕ} (hm : Odd m)
    (hN : N = D*m) (hev : 2 ∣ N) (hn : 0 < N) :
    ∑ j ∈ range N, pattern p D j = 1 := by
  have hp0 := pattern_interval hp (u := 0) (v := N-1) (by omega) hm
    ((show 0 + (N-1) + 1 = N by omega).trans hN) (by omega)
  rw [show N-1+1=N by omega, sum_Ico_eq_sub _ (by omega)] at hp0
  have h : pattern p D 0 = 0 := by simp [pattern, middle]
  simpa [h] using hp0

theorem period_any (p : ℕ) {N : ℕ} (h : D ∣ N) (a : ℕ) :
    ∑ j ∈ Ico a (a+N), pattern p D j = ∑ j ∈ range N, pattern p D j := by
  apply add_left_cancel (a := ∑ j ∈ range a, pattern p D j)
  rw [sum_range_add_sum_Ico _ (by omega), Nat.add_comm a N, sum_range_add, add_comm _ (∑ _ ∈ range N, _)]
  simp only [pattern_period p h]

/-- If the gap has odd length, reflect it about its middle. Otherwise the
gap consists of an odd number of periods and can be shifted to start at zero. -/
theorem find_test (hp : Odd p) (hu : u < v) :
    ∃ i : ℕ, 2^i ≤ 2*v ∧
      ∑ j ∈ Ico (u+1) (v+1), pattern p (2^i) j = 1 := by
  let E := if 2 ∣ v-u then v-u else u+v+1
  have he : 2 ∣ E := by unfold E; split <;> omega
  have hE : 0 < E := by unfold E; split <;> omega
  obtain ⟨i,m,hm,eq⟩ := Nat.exists_eq_two_pow_mul_odd hE.ne'
  have dv : 2^i ∣ E := ⟨m,eq⟩
  have cp := (Nat.coprime_two_right.mpr hp).pow_right i
  refine ⟨i, (Nat.le_of_dvd hE dv).trans (by unfold E; split <;> omega), ?_⟩
  by_cases ev : 2 ∣ v-u
  · rw [show v+1=u+1+E by simp only [E, if_pos ev]; omega,
        period_any p dv, period_sum cp hm eq he hE]
  · unfold E at eq he
    rw [if_neg ev] at eq he
    exact pattern_interval cp hu hm eq he

/-- An inverse power of two distinguishes any two lengths in the lower
third, with all positions included. Odd composite moduli are allowed. -/
theorem dyadic_lower (hp : Odd p) (hu : u < v) (hv : 3*v < p) :
    ∃ i : ℕ, 2^i ≤ 2*v ∧
      ∑ j ∈ Ico (u+1) (v+1), middle p ((((2^i : ℕ) : ZMod p)⁻¹ * j).val) = 1 := by
  haveI : NeZero p := ⟨by omega⟩
  obtain ⟨i,hi,hs⟩ := find_test hp hu
  refine ⟨i,hi,?_⟩
  rw [← hs]
  apply sum_congr rfl
  intro j hj
  simp only [mem_Ico] at hj
  have cp := (Nat.coprime_two_right.mpr hp).pow_right i
  apply transfer cp (no_three i) (by omega) (ZMod.val_lt _)
  have h : (((2^i : ℕ) : ZMod p) * ((((2^i : ℕ) : ZMod p)⁻¹ * j).val : ZMod p)) = (j : ZMod p) := by
    rw [ZMod.natCast_zmod_val, ← mul_assoc, ZMod.coe_mul_inv_eq_one _ cp.symm, one_mul]
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (show j < p by omega)] at h
  exact h

theorem dyadic_lower_separates (hp : Odd p) (hu : u < v) (hv : 3*v < p) :
    ∃ i : ℕ, 2^i ≤ 2*v ∧
      (∑ j ∈ Ico (u+1) (v+1), middle p ((((2^i : ℕ) : ZMod p)⁻¹ * j).val)) ≠
      ∑ j ∈ Ico (u+1) (v+1), middle p j := by
  obtain ⟨i, hi, hs⟩ := dyadic_lower hp hu hv
  refine ⟨i, hi, ?_⟩
  rw [hs, sum_eq_zero]
  · exact one_ne_zero
  intro j hj
  simp only [mem_Ico] at hj
  unfold middle
  exact if_neg (by omega)

/-! ## The actual group of residues modulo sign at prime p

Squaring maps opposite pairs bijectively onto the squares subgroup. This
model of the quotient avoids ever counting the two signs separately. -/
section Prime
variable [Fact p.Prime]

abbrev Pairs (p : ℕ) [Fact p.Prime] := (powMonoidHom (α := (ZMod p)ˣ) 2).range

def encode (x : ZMod p) (hx : x ≠ 0) : Pairs p :=
  ⟨(Units.mk0 x hx)^2, MonoidHom.mem_range.mpr ⟨Units.mk0 x hx, rfl⟩⟩

def value (g : Pairs p) : ZMod p := g.val.val

theorem value_encode (x : ZMod p) (hx : x ≠ 0) :
    value (encode x hx) = x^2 := by
  change (((Units.mk0 x hx)^2 : (ZMod p)ˣ) : ZMod p) = _
  rw [Units.val_pow_eq_pow_val, Units.val_mk0]

theorem value_mul (g h : Pairs p) : value (g*h) = value g * value h := rfl

theorem value_inj : Function.Injective (value (p := p)) := by
  intro a b hab
  exact Subtype.ext (Units.ext hab)

noncomputable def root (g : Pairs p) : (ZMod p)ˣ :=
  Classical.choose (MonoidHom.mem_range.mp g.property)

theorem root_sq (g : Pairs p) : ((root g : (ZMod p)ˣ) : ZMod p)^2 = value g := by
  have e : root g ^ 2 = g.val := Classical.choose_spec (MonoidHom.mem_range.mp g.property)
  rw [← Units.val_pow_eq_pow_val, e]
  rfl

noncomputable def rep (g : Pairs p) : ℕ :=
  let z := (root g : ZMod p)
  min z.val (p-z.val)

theorem rep_bounds (g : Pairs p) : 0 < rep g ∧ 2*rep g ≤ p := by
  have h := ZMod.val_pos.mpr (root g).ne_zero
  have h' := (root g : ZMod p).val_lt
  unfold rep
  dsimp only
  omega

theorem rep_lt (g : Pairs p) : rep g < p := by
  have := rep_bounds g
  omega

theorem rep_sq (g : Pairs p) : (rep g : ZMod p)^2 = value g := by
  rw [← root_sq]
  let z := (root g : ZMod p)
  change ((min z.val (p-z.val) : ℕ) : ZMod p)^2 = z^2
  by_cases h : z.val ≤ p-z.val
  · rw [min_eq_left h, ZMod.natCast_zmod_val]
  · rw [min_eq_right (by omega : p-z.val ≤ z.val), Nat.cast_sub z.val_lt.le,
        ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val, neg_sq]

theorem rep_inj : Function.Injective (rep (p := p)) := by
  intro a b h
  apply value_inj
  rw [← rep_sq, ← rep_sq, h]

theorem rep_of_sq (g : Pairs p) (z : ZMod p) (eq : z^2 = value g) :
    rep g = z.val ∨ rep g + z.val = p := by
  have hn : z ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at eq
    exact g.val.ne_zero eq.symm
  haveI : NeZero z := ⟨hn⟩
  have hs := (rep_sq g).trans eq.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · left
    rw [← h, ZMod.val_natCast_of_lt (rep_lt _)]
  · have e := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (rep_lt _), ZMod.val_neg_of_ne_zero] at e
    have := z.val_lt
    omega

theorem rep_onto (j : ℕ) (hj : 0 < j) (hu : 2*j ≤ p) :
    ∃ g : Pairs p, rep g = j := by
  have hval : (j : ZMod p).val = j := ZMod.val_natCast_of_lt (by omega)
  have hn : (j : ZMod p) ≠ 0 := ZMod.val_pos.mp (by omega)
  let g := encode (j : ZMod p) hn
  have h := rep_of_sq g _ (value_encode _ hn).symm
  have := rep_bounds g
  exact ⟨g, by omega⟩

theorem middle_of_sq (g : Pairs p) (z : ZMod p) (eq : z^2 = value g) :
    middle p (rep g) = middle p z.val := by
  have := rep_of_sq g z eq
  unfold middle
  split_ifs <;> first | rfl | omega

def twiceElt (hpp : 2 < p) : Pairs p :=
  encode ((2 : ℕ) : ZMod p) (ZMod.val_pos.mp (by rw [ZMod.val_natCast_of_lt hpp]; decide))

theorem rep_double (hpp : 2 < p) (g : Pairs p) :
    rep (twiceElt hpp * g) = 2*rep g % p ∨ rep (twiceElt hpp * g) + 2*rep g % p = p := by
  rw [← ZMod.val_natCast, Nat.cast_mul]
  apply rep_of_sq
  rw [mul_pow, rep_sq, value_mul, twiceElt, value_encode]

theorem pow_double (hpp : 2 < p) (i : ℕ) :
    value ((twiceElt hpp)^i) = (((2^i : ℕ) : ZMod p))^2 := by
  induction i with
  | zero =>
    rw [pow_zero, pow_zero, Nat.cast_one, one_pow]
    rfl
  | succ i ih =>
    rw [pow_succ, value_mul, ih, twiceElt, value_encode, Nat.pow_succ, Nat.cast_mul, mul_pow]


noncomputable def firstPairs (p k : ℕ) [Fact p.Prime] : Finset (Pairs p) :=
  univ.filter (fun i => rep i ≤ k)

noncomputable def J (g : Pairs p) : ZMod 2 := middle p (rep g)

theorem prefix_sum (k : ℕ) (hk : 2*k ≤ p) (x : Pairs p) (z : ZMod p)
    (he : z^2 = value x) :
    total (firstPairs p k) J x = ∑ j ∈ Ico 1 (k+1), middle p ((z*j).val) := by
  unfold total
  apply sum_bij (fun g _ => rep g)
  · intro g hg
    simp only [firstPairs, mem_filter, mem_univ, true_and] at hg
    rw [mem_Ico]
    have := rep_bounds g
    omega
  · intro g _ h _ hgh
    exact rep_inj hgh
  · intro j hj
    rw [mem_Ico] at hj
    obtain ⟨g,hg⟩ := rep_onto (p := p) j (by omega) (by omega)
    exact ⟨g, by simp [firstPairs,hg]; omega, hg⟩
  · intro g _
    apply middle_of_sq
    rw [mul_pow, he, rep_sq, value_mul]

theorem prefix_not_doubling (hpp : 2 < p) (hp : Odd p) (k : ℕ)
    (hk : 0 < k) (hu : 3*k < p) :
    ∃ y, total (firstPairs p k) J (twiceElt hpp*y) ≠ total (firstPairs p k) J y := by
  by_contra! h
  have step (i : ℕ) :
      total (firstPairs p k) J (((twiceElt hpp)^i)⁻¹) = total (firstPairs p k) J 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← h, pow_succ', mul_inv_rev, ← mul_assoc,
          mul_comm (twiceElt hpp), mul_assoc, mul_inv_cancel, mul_one]
      exact ih
  obtain ⟨i,_,hsep⟩ := dyadic_lower_separates hp hk hu
  apply hsep
  have hs : (((2^i : ℕ) : ZMod p)⁻¹)^2 = value (((twiceElt hpp)^i)⁻¹) := by
    rw [inv_pow, ← pow_double hpp]
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← value_mul, inv_mul_cancel]
    rfl
  have v := step i
  rw [prefix_sum k (by omega) _ _ hs, prefix_sum k (by omega) 1 1 (by rw [one_pow]; rfl)] at v
  refine v.trans (sum_congr rfl ?_)
  intro j hj
  simp only [mem_Ico] at hj
  rw [one_mul, ZMod.val_natCast_of_lt (by omega : j < p)]

theorem prime_residue (hp : 7 ≤ p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have pp := Fact.out (p := p.Prime)
  have odd := pp.eq_two_or_odd
  have ht : ¬3 ∣ p := fun h => by
    have := (pp.dvd_iff_eq (by decide : 3 ≠ 1)).mp h
    omega
  omega

/-- The transfer with no smaller-prefix or group-existence hypotheses. -/
theorem fourth_nonperiod_pairs (hp : 7 ≤ p) :
    ¬∀ x, total (firstPairs p (p/3)) J ((twiceElt (by omega : 2 < p))^2*x) =
      total (firstPairs p (p/3)) J x := by
  have h6 := prime_residue hp
  have hd : 2 < p := by omega
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have ht : firstPairs p (p/6) = univ.filter (fun i : Pairs p =>
      6*rep i < p ∨ 5*p < 6*rep i) := by
    ext i
    simp only [firstPairs, mem_filter, mem_univ, true_and]
    have := rep_bounds i
    omega
  have hs : firstPairs p (p/3) = univ.filter (fun i : Pairs p =>
      3*rep i < p ∨ 2*p < 3*rep i) := by
    ext i
    simp only [firstPairs, mem_filter, mem_univ, true_and]
    have := rep_bounds i
    omega
  have hn := prefix_not_doubling hd ho (p/6) (by omega) (by omega)
  rw [ht] at hn
  rw [hs]
  exact fourth_nonperiod (twiceElt hd) p h6 rep
    (fun i => ⟨(rep_bounds i).1, rep_lt i⟩) (rep_double hd) hn

/-- An entirely numerical form of the nonperiod at the third cutoff. -/
theorem fourth_nonperiod_nat (hp : 7 ≤ p) :
    ∃ x : ℕ, 0 < x ∧ x < p ∧
      (∑ j ∈ Ico 1 (p/3+1), middle p (4*x*j % p)) ≠
      ∑ j ∈ Ico 1 (p/3+1), middle p (x*j % p) := by
  obtain ⟨g, hg⟩ := not_forall.mp (fourth_nonperiod_pairs hp)
  refine ⟨rep g, (rep_bounds g).1, rep_lt g, ?_⟩
  have sq : (((4*rep g : ℕ) : ZMod p))^2 =
      value ((twiceElt (by omega : 2 < p))^2 * g) := by
    rw [value_mul, pow_double, Nat.cast_mul, mul_pow, rep_sq]
    rfl
  rw [prefix_sum _ (by omega) _ _ sq, prefix_sum _ (by omega) _ _ (rep_sq g)] at hg
  simpa only [← Nat.cast_mul, ZMod.val_natCast] using hg

end Prime
end FirstPrimes.Dyadic
#print axioms FirstPrimes.Dyadic.dyadic_lower_separates
#print axioms FirstPrimes.Dyadic.prefix_not_doubling
#print axioms FirstPrimes.Dyadic.fourth_nonperiod_pairs
#print axioms FirstPrimes.Dyadic.fourth_nonperiod_nat
