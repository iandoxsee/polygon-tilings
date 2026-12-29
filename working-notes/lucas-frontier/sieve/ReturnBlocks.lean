import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A parity identity for two returned floor tests.
All sums below include the positions divisible by q. The only unit
condition on a position is coprimality to h. We need no primality
assumption on q and no squarefreeness condition on h. -/

namespace FirstPrimes.ReturnBlocks
open Finset
abbrev Bit := ZMod 2

def S (v j r : ℕ) := r*j/v + j/v

def triple (q j r : ℕ) := S q j r + S (3*q) j r + S 3 j r

def row (i j : ℕ) :=
  if i%3 = 0 then j + i/3 + 1 else if i%3 = 1 then 0 else j + i/3

def errorBit (i b : ℕ) :=
  if i%3 = 0 then 1 else if i%3 = 1 then b else 0

def unitAt (h j : ℕ) : Bit := if h.Coprime j then 1 else 0

def gap (h q r j : ℕ) : Bit :=
  unitAt h j * ((triple q j r : Bit) + (S q j (q+2) : Bit))

variable {h m q r i j b : ℕ}

private theorem twice (t : Bit) : t+t = 0 := by revert t; decide

private theorem div_exact {x a : ℕ} (hb : b < q) (he : x = a*q+b) :
    x/q = a := by
  rw [he, Nat.add_comm, Nat.mul_comm a q, Nat.add_mul_div_left _ _ (by omega : 0<q),
    Nat.div_eq_of_lt hb, zero_add]

private theorem r_floor (hr : 2*r = 3*q+1) (hj : j = i*q+b) (hb : b<q) :
    r*j/q = (3*j+i)/2 := by
  have he : 2*(r*j) = (3*j+i)*q + b := by
    rw [← mul_assoc, hr]
    nlinarith only [hj]
  have d := div_exact hb he
  rw [← d, Nat.div_div_eq_div_mul, mul_comm q 2, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]

private theorem third_floor (hq : q%4 = 3) (hr : 2*r = 3*q+1) (hj : ¬ 3 ∣ j) :
    S 3 j r % 2 = 1 := by
  have e : r = 6*(q/4) + 5 := by omega
  rw [Nat.dvd_iff_mod_eq_zero] at hj
  rw [S, e, add_mul, mul_assoc 6]
  rcases (show j%3=1 ∨ j%3=2 by omega) with h|h <;> omega

set_option maxHeartbeats 800000 in
private theorem rows (i j v : ℕ) (hv : v%2 = 1) :
    ((3*j+i)/2 + i + ((3*j+i)/2/3+i/3) + v) % 2 = row i j % 2 := by
  unfold row
  split_ifs <;> rcases (show (j+i/3)%2=0 ∨ (j+i/3)%2=1 by omega) with h|h <;> omega

theorem triple_floor (hq : q%4 = 3) (hr : 2*r = 3*q+1) (hj : j = i*q+b)
    (hb : b<q) (h3 : ¬ 3 ∣ j) : triple q j r % 2 = row i j % 2 := by
  change (r*j/q + j/q + (r*j/(3*q) + j/(3*q)) + S 3 j r)%2 = _
  rw [Nat.mul_comm 3 q, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul, r_floor hr hj hb, div_exact hb hj]
  exact rows i j _ (third_floor hq hr h3)

theorem other_floor (hq : q = 2*m+1) (hj : j = i*q+b) (hb : b<q) :
    S q j (q+2) = j + 3*i + (if m<b then 1 else 0) := by
  have eq : (q+2)*j = (j+2*i)*q + 2*b := by
    rw [hj]
    ring
  rw [S, div_exact hb hj]
  split
  · have d : (q+2)*j/q = j+2*i+1 := by
      apply div_exact (b := 2*b-q) (by omega)
      rw [add_mul _ 1 q, one_mul]
      omega
    omega
  · rw [div_exact (by omega : 2*b < q) eq]
    omega

private theorem row_gap (hq : q%4 = 3) (hj : j = i*q+b) :
    (row i j + j + 3*i) % 2 = errorBit i b % 2 := by
  have e : j = 2*(i*(q/2))+i+b := by
    rw [hj]
    nlinarith only [congrArg (i*·) (show q = 2*(q/2)+1 by omega)]
  unfold row errorBit
  split_ifs <;> omega

theorem pointwise (hh : 3 ∣ h) (hq : q = 2*m+1) (hq4 : q%4 = 3)
    (hr : 2*r = 3*q+1) (hj : j = i*q+b) (hb : b<q) :
    gap h q r j =
      unitAt h j * ((errorBit i b : Bit) + if m<b then 1 else 0) := by
  unfold gap
  by_cases u : h.Coprime j
  · have h3 : ¬ 3 ∣ j := fun e => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) hh e u
    have t := triple_floor hq4 hr hj hb h3
    have s := row_gap hq4 hj
    congr 1
    rw [← Nat.cast_add, other_floor hq hj hb]
    split_ifs
    · rw [← Nat.cast_one (R := Bit), ← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
      unfold Nat.ModEq
      omega
    · rw [add_zero, add_zero, ZMod.natCast_eq_natCast_iff]
      unfold Nat.ModEq
      omega
  · simp [unitAt, u]

/-- Prefix through t inclusive. For the functions in the theorem the
zero term vanishes, so this starts the count at position one. -/
def through (f : ℕ → Bit) (t : ℕ) := ∑ j ∈ range (t+1), f j

def segment (f : ℕ → Bit) (s t : ℕ) := ∑ j ∈ range t, f (s + (j+1))

def C (h : ℕ) := through (unitAt h)

theorem join (f : ℕ → Bit) (s t : ℕ) :
    through f (s+t) = through f s + segment f s t := by
  rw [through, show s+t+1=s+1+t by omega, sum_range_add, through, segment]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [show s+1+j=s+(j+1) by omega]

theorem split_segment (f : ℕ → Bit) (s t u : ℕ) :
    segment f s (t+u) = segment f s t + segment f (s+t) u := by
  unfold segment
  rw [sum_range_add]
  simp only [Nat.add_assoc]

theorem unit_shift (hm : h ∣ m) (j : ℕ) : unitAt h (j+m) = unitAt h j := by
  have e : j+m ≡ j [MOD h] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr hm).add_left j
  have g : h.gcd (j+m) = h.gcd j := by rw [Nat.gcd_comm, e.gcd_eq, Nat.gcd_comm]
  simp only [unitAt, Nat.coprime_iff_gcd_eq_one, g]

theorem count_shift (hh : 2 < h) (hm : h ∣ m) (j : ℕ) : C h (j+m) = C h j := by
  have base (k : ℕ) : C h (k+h) = C h k := by
    have zero : ∑ j ∈ range h, unitAt h j = 0 := by
      rw [show (∑ j ∈ range h, unitAt h j) = (h.totient : Bit) by
        simp only [unitAt, sum_boole, Nat.totient_eq_card_coprime]]
      obtain ⟨z, hz⟩ := Nat.totient_even hh
      rw [hz, Nat.cast_add, twice]
    unfold C through
    rw [show k+h+1=h+(k+1) by omega, sum_range_add, zero, zero_add]
    apply sum_congr rfl
    intro l _
    rw [Nat.add_comm, unit_shift (dvd_refl h)]
  obtain ⟨d,rfl⟩ := hm
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.mul_succ, ← Nat.add_assoc, base, ih]

theorem half_count (hh : 2 < h) (hm : h ∣ m) (s : ℕ) :
    segment (unitAt h) s m = 0 := by
  have e := count_shift hh hm s
  rw [C, join] at e
  exact add_left_cancel (e.trans (add_zero _).symm)

theorem endpoint (hh : 3 ∣ h) (hq : q = 2*m+1) (hq4 : q%4 = 3)
    (hr : 2*r = 3*q+1) (i : ℕ) : gap h q r (i*q) = 0 := by
  rw [pointwise hh hq hq4 hr (b := 0) (i := i) (by omega) (by omega)]
  by_cases h0 : i % 3 = 0
  · have bad : ¬ h.Coprime (i*q) := Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3)
      hh (dvd_mul_of_dvd_left (Nat.dvd_iff_mod_eq_zero.mpr h0) _)
    simp [unitAt, bad]
  · simp [errorBit, h0]

/-- Pair a position with the position m places later. On the middle
block the two bits agree. Otherwise their sum is exactly the unit bit. -/
theorem pair (hh : 3 ∣ h) (hm : h ∣ m) (hq : q = 2*m+1) (hq4 : q%4 = 3)
    (hr : 2*r = 3*q+1) (i : ℕ) (hb : 0<b) (hb' : b≤m) :
    gap h q r (i*q+b) + gap h q r (i*q + (b+m)) =
      if i%3 = 1 then 0 else unitAt h (i*q+b) := by
  rw [pointwise hh hq hq4 hr (i := i) (b := b) rfl (by omega),
      pointwise hh hq hq4 hr (i := i) (b := b+m) rfl (by omega),
      if_neg (by omega : ¬ m<b), if_pos (by omega : m<b+m),
      ← Nat.add_assoc, unit_shift hm (i*q+b), ← mul_add]
  have mo : (m : Bit) = 1 := by
    rw [← Nat.cast_one (R := Bit), ZMod.natCast_eq_natCast_iff]
    unfold Nat.ModEq
    omega
  unfold errorBit
  by_cases e : i%3 = 1
  · simp only [if_neg (show i%3 ≠ 0 by omega), if_pos e, Nat.cast_add, mo, add_zero,
      add_assoc, twice, mul_zero]
  · simp only [if_neg e, add_zero, ← add_assoc, twice, zero_add, mul_one]

theorem complete (h2 : 2<h) (hh : 3 ∣ h) (hm : h ∣ m) (hq : q = 2*m+1)
    (hq4 : q%4 = 3) (hr : 2*r = 3*q+1) (i : ℕ) :
    segment (gap h q r) (i*q) (m+m) = 0 := by
  rw [split_segment, segment, segment, ← sum_add_distrib]
  have eq : ∀ j ∈ range m,
      gap h q r (i*q+(j+1)) + gap h q r (i*q+m+(j+1)) =
        if i%3 = 1 then 0 else unitAt h (i*q+(j+1)) := by
    intro j hj
    rw [show i*q+m+(j+1) = i*q+(j+1+m) by omega]
    exact pair hh hm hq hq4 hr i (by omega) (mem_range.mp hj)
  rw [sum_congr rfl eq]
  by_cases e : i%3=1
  · simp [e]
  · simp only [if_neg e]
    exact half_count h2 hm _

theorem finished (h2 : 2<h) (hh : 3 ∣ h) (hm : h ∣ m) (hq : q = 2*m+1)
    (hq4 : q%4 = 3) (hr : 2*r = 3*q+1) (i : ℕ) :
    through (gap h q r) (i*q) = 0 := by
  induction i with
  | zero => simpa [through] using endpoint hh hq hq4 hr 0
  | succ i ih =>
    have eq : (i+1)*q = i*q+(m+m)+1 := by rw [Nat.succ_mul]; omega
    have e := endpoint hh hq hq4 hr (i+1)
    rw [eq] at e
    rw [eq, join _ _ 1, join, ih, complete h2 hh hm hq hq4 hr]
    simp [segment, e]

def baseBit (i : ℕ) : Bit := if i%3 = 0 then 1 else 0
def middle (i : ℕ) : Bit := if i%3 = 1 then 1 else 0
def weighted (h i q j : ℕ) : Bit := unitAt h j * ((j : Bit) + (↑(i*q) : Bit))

private theorem affine (i q b : ℕ) :
    (errorBit i b : Bit) = baseBit i + middle i * ((↑(i*q+b) : Bit) + (↑(i*q) : Bit)) := by
  have e : (↑(i*q+b) : Bit) + (↑(i*q) : Bit) = (b : Bit) := by
    rw [Nat.cast_add, add_comm _ (b : Bit), add_assoc, twice, add_zero]
  rw [e]
  unfold baseBit middle errorBit
  split_ifs <;> first | omega | simp

private theorem head_part (hh : 3 ∣ h) (hq : q = 2*m+1) (hq4 : q%4 = 3)
    (hr : 2*r = 3*q+1) (i : ℕ) {u : ℕ} (hu : u≤m) :
    segment (gap h q r) (i*q) u =
    baseBit i * segment (unitAt h) (i*q) u + middle i * segment (weighted h i q) (i*q) u := by
  unfold segment
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have le : j+1 ≤ m := (mem_range.mp hj).trans_le hu
  rw [pointwise hh hq hq4 hr (i := i) (b := j+1) rfl (by omega),
      if_neg (not_lt.mpr le), add_zero, affine, weighted]
  ring

private theorem tail_part (hh : 3 ∣ h) (hq : q = 2*m+1) (hq4 : q%4 = 3)
    (hr : 2*r = 3*q+1) (i : ℕ) {u : ℕ} (hu : m+u<q) :
    segment (gap h q r) (i*q+m) u =
    (baseBit i + 1) * segment (unitAt h) (i*q+m) u +
      middle i * segment (weighted h i q) (i*q+m) u := by
  unfold segment
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hj := mem_range.mp hj
  rw [Nat.add_assoc (i*q) m (j+1), pointwise hh hq hq4 hr (i := i) (b := m+(j+1))
      rfl (by omega), if_pos (by omega : m < m+(j+1)), affine, weighted]
  ring

theorem last_part (h2 : 2<h) (hh : 3 ∣ h) (hm : h ∣ m) (hq : q = 2*m+1)
    (hq4 : q%4 = 3) (hr : 2*r = 3*q+1) (i : ℕ) (hb : b<q) :
    segment (gap h q r) (i*q) b =
    (baseBit i + if m<b then 1 else 0) * segment (unitAt h) (i*q) b +
      middle i * segment (weighted h i q) (i*q) b := by
  by_cases le : m < b
  · obtain ⟨u, e⟩ := Nat.exists_eq_add_of_le le.le
    rw [if_pos le, e, split_segment, split_segment (unitAt h), split_segment (weighted h i q),
        head_part hh hq hq4 hr i le_rfl, tail_part hh hq hq4 hr i (by omega),
        half_count h2 hm]
    ring
  · rw [if_neg le, add_zero]
    exact head_part hh hq hq4 hr i (le_of_not_gt le)

theorem segment_count (h2 : 2<h) (hm : h ∣ m) (hq : q = 2*m+1) (i b : ℕ) :
    segment (unitAt h) (i*q) b = C h (i*q+b) + C h i := by
  have e : C h (i*q) = C h i := by
    have dv : h ∣ i*(2*m) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hm _) _
    rw [hq, Nat.mul_add, Nat.mul_one, Nat.add_comm, count_shift h2 dv]
  unfold C at e ⊢
  rw [join, ← e, add_comm (through _ _), add_assoc, twice, add_zero]

/-- At every cutoff the only obstruction remaining in the middle
third is a parity sum over odd offsets in the last block. -/
theorem all_cutoffs (h2 : 2<h) (hh : 3 ∣ h) (hm : h ∣ m) (hq : q = 2*m+1)
    (hq4 : q%4 = 3) (hr : 2*r = 3*q+1) (K : ℕ) :
    let a := K/q
    let b := K%q
    through (gap h q r) K = (baseBit a + if m<b then 1 else 0) * (C h K + C h a) +
      middle a * segment (weighted h a q) (a*q) b := by
  let a := K/q
  let b := K%q
  have e : a*q+b=K := by
    unfold a b
    rw [mul_comm, Nat.div_add_mod]
  have hb : b < q := Nat.mod_lt K (by omega)
  calc
    through (gap h q r) K = through (gap h q r) (a*q+b) := by rw [e]
    _ = _ := by
      rw [join, finished h2 hh hm hq hq4 hr, zero_add, last_part h2 hh hm hq hq4 hr a hb,
        segment_count h2 hm hq, e]

theorem remove_multiples (hp : q.Prime) (hc : h.Coprime q) (K : ℕ) :
    C h K = C (h*q) K + C h (K/q) := by
  have mult : C h (K/q) =
      ∑ j ∈ range (K+1), if q ∣ j then unitAt h j else 0 := by
    rw [C, through, ← sum_filter]
    apply sum_nbij (fun i => i*q)
    · intro i hi
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_div_iff_mul_le hp.pos).mp (Nat.le_of_lt_succ (mem_range.mp hi)))),
        Nat.dvd_mul_left q i⟩
    · intro i _ j _ e
      exact Nat.mul_right_cancel hp.pos e
    · intro j hj
      obtain ⟨hj,d⟩ := mem_filter.mp hj
      refine ⟨j/q, mem_range.mpr ?_, Nat.div_mul_cancel d⟩
      apply Nat.lt_succ_of_le
      rw [Nat.le_div_iff_mul_le hp.pos, Nat.div_mul_cancel d]
      exact Nat.le_of_lt_succ (mem_range.mp hj)
    · intro i _
      have equival : h.Coprime (i*q) ↔ h.Coprime i :=
        Nat.coprime_mul_iff_right.trans (and_iff_left hc)
      simp only [unitAt, equival]
  rw [mult, C, C, through, through, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases d : q ∣ j <;>
    simp [unitAt, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd, d]

/-- The two raw tests at an arbitrary prefix. -/
def first (h q r K : ℕ) : Bit :=
  ∑ j ∈ range (K+1), unitAt h j * (triple q j r : Bit)

def second (h q K : ℕ) : Bit :=
  ∑ j ∈ range (K+1), unitAt h j * (S q j (q+2) : Bit)

theorem gap_split (h q r K : ℕ) :
    through (gap h q r) K = first h q r K + second h q K := by
  simp only [through, gap, mul_add, sum_add_distrib, first, second]

theorem equal_tests (h2 : 2<h) (hh : 3 ∣ h) (hm : h ∣ m) (hq : q = 2*m+1)
    (hq4 : q%4 = 3) (hr : 2*r = 3*q+1) (K : ℕ) (mass : C h K = C h (K/q))
    (cut : (K/q)%3 ≠ 1) : first h q r K = second h q K := by
  have e := all_cutoffs h2 hh hm hq hq4 hr K
  simp only [gap_split, mass, twice, mul_zero, middle, if_neg cut, zero_mul, add_zero] at e
  exact (show ∀ x y : Bit, x+y=0 → x=y by decide) _ _ e

theorem filtered_gap (hh : 3 ∣ h) (hq : q = 2*m+1) (hq4 : q%4 = 3)
    (hr : 2*r = 3*q+1) (hp : q.Prime) (K : ℕ) :
    through (gap (h*q) q r) K = through (gap h q r) K := by
  apply sum_congr rfl
  intro j _
  by_cases d : q ∣ j
  · obtain ⟨z, rfl⟩ := d
    rw [Nat.mul_comm q z, endpoint hh hq hq4 hr z]
    have no := Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.dvd_mul_left q h) (Nat.dvd_mul_left q z)
    simp [gap, unitAt, no]
  · simp [gap, unitAt, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd, d]

theorem filtered_contradiction (h2 : 2<h) (hh : 3 ∣ h) (hm : h ∣ m)
    (hq : q = 2*m+1) (hq4 : q%4 = 3) (hr : 2*r = 3*q+1) (hp : q.Prime) (K : ℕ)
    (mass : C (h*q) K = 0) (cut : (K/q)%3 ≠ 1)
    (different : first (h*q) q r K ≠ second (h*q) q K) : False := by
  have hc : h.Coprime q := by
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd]
    intro d
    have := Nat.le_of_dvd (by omega : 0<h) d
    have e : 0<m := by have := hp.one_lt; omega
    have := Nat.le_of_dvd e hm
    omega
  have count := remove_multiples hp hc K
  rw [mass, zero_add] at count
  have result := equal_tests h2 hh hm hq hq4 hr K count cut
  have g := filtered_gap hh hq hq4 hr hp K
  rw [gap_split, gap_split, result, twice] at g
  exact different ((show ∀ x y : Bit, x+y=0 → x=y by decide) _ _ g)

/-! The retained level 3 also has a direct description in the same
blocks. Its multiplier 4q+1 is 1 modulo q and -1 modulo 3. -/

def level (h q j : ℕ) : Bit :=
  unitAt h j * ((S (3*q) j (4*q+1) + S 3 j (4*q+1) : ℕ) : Bit)

private theorem level_row (i j v : ℕ) (h3 : ¬ 3 ∣ j) (hv : v%2=1) :
    ((4*j+i)/3 + i/3 + v)%2 = (if j%3 = (i+2)%3 then 1 else 0) := by
  rw [Nat.dvd_iff_mod_eq_zero] at h3
  rcases (show j%3=1 ∨ j%3=2 by omega) with u|u <;>
    rcases (show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega) with w|w|w <;>
    split <;> omega

private theorem shifted_residue (hh : 3 ∣ h) (hm : h ∣ m) (hq : q = 2*m+1)
    (i b : ℕ) : (i*q+b)%3 = (i+b)%3 := by
  have hm3 := Nat.dvd_iff_mod_eq_zero.mp (hh.trans hm)
  have hq3 : q%3=1 := by omega
  rw [Nat.add_mod, Nat.mul_mod, hq3, mul_one, Nat.mod_mod, ← Nat.add_mod]

theorem level_formula (hh : 3 ∣ h) (hm : h ∣ m) (hq : q = 2*m+1)
    (hj : j = i*q+b) (hb : b<q) :
    level h q j = if b%3=2 then unitAt h j else 0 := by
  by_cases u : h.Coprime j
  · have h3 : ¬ 3 ∣ j := fun e => Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) hh e u
    have hm3 := Nat.dvd_iff_mod_eq_zero.mp (hh.trans hm)
    have t : S 3 j (4*q+1) % 2 = 1 := by
      have e : 4*q+1 = 12*(q/3) + 5 := by omega
      rw [Nat.dvd_iff_mod_eq_zero] at h3
      rw [S, e, add_mul, mul_assoc 12]
      rcases (show j%3=1 ∨ j%3=2 by omega) with h|h <;> omega
    have d : (4*q+1)*j/q = 4*j+i := by
      apply div_exact hb
      rw [hj]
      ring
    have e : (S (3*q) j (4*q+1) + S 3 j (4*q+1))%2 =
        if b%3=2 then 1 else 0 := by
      change ((4*q+1)*j/(3*q) + j/(3*q) + S 3 j (4*q+1))%2 = _
      rw [Nat.mul_comm 3 q, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, d,
        div_exact hb hj, level_row _ _ _ h3 t, hj, shifted_residue hh hm hq]
      split_ifs <;> omega
    unfold level
    split
    next y =>
      rw [if_pos y] at e
      have one : ((S (3*q) j (4*q+1) + S 3 j (4*q+1) : ℕ) : Bit) = 1 := by
        rw [← Nat.cast_one (R := Bit), ZMod.natCast_eq_natCast_iff]
        exact e
      rw [one, mul_one]
    next y =>
      rw [if_neg y] at e
      rw [show ((S (3*q) j (4*q+1) + S 3 j (4*q+1) : ℕ) : Bit) = 0 from
        (CharP.cast_eq_zero_iff _ 2 _).mpr (Nat.dvd_iff_mod_eq_zero.mpr e), mul_zero]
  · simp [level, unitAt, u]

theorem level_finished (hh : 3 ∣ h) (hm : h ∣ m) (hq : q = 2*m+1) (i : ℕ) :
    through (level h q) (i*q) = 0 := by
  have endpt (j : ℕ) : level h q (j*q) = 0 := by
    rw [level_formula hh hm hq (i := j) (b := 0) (by omega) (by omega)]
    simp
  induction i with
  | zero => simpa [through] using endpt 0
  | succ i ih =>
    have eq : (i+1)*q = i*q+(m+m)+1 := by rw [Nat.succ_mul]; omega
    have e := endpt (i+1)
    rw [eq] at e
    rw [eq, join _ _ 1, join, ih, zero_add, split_segment]
    have halves : segment (level h q) (i*q+m) m = segment (level h q) (i*q) m := by
      apply sum_congr rfl
      intro j hj
      have a := mem_range.mp hj
      have hm3 := Nat.dvd_iff_mod_eq_zero.mp (hh.trans hm)
      rw [show i*q+m+(j+1)=i*q+(j+1+m) by omega,
          level_formula hh hm hq (i := i) (b := j+1+m) rfl (by omega),
          level_formula hh hm hq (i := i) (b := j+1) rfl (by omega), ← Nat.add_assoc,
          unit_shift hm (i*q+(j+1)), show (j+1+m)%3=(j+1)%3 by omega]
    rw [halves, twice, zero_add]
    simpa [segment] using e

theorem level_cut (hh : 3 ∣ h) (hm : h ∣ m) (hq : q = 2*m+1) (K : ℕ)
    (hit : through (level h q) K = 1) : (K/q)%3 ≠ 1 := by
  intro bad
  let i := K/q
  let b := K%q
  have hb : b<q := Nat.mod_lt K (by omega)
  have e : i*q+b = K := by unfold i b; rw [mul_comm, Nat.div_add_mod]
  have empty : segment (level h q) (i*q) b = 0 := by
    apply sum_eq_zero
    intro j hj
    have le := mem_range.mp hj
    rw [level_formula hh hm hq (i := i) (b := j+1) rfl (by omega)]
    split
    next h3 =>
      have dv : 3 ∣ i*q+(j+1) := by
        rw [Nat.dvd_iff_mod_eq_zero, shifted_residue hh hm hq]
        change i%3=1 at bad
        omega
      simp [unitAt, Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) hh dv]
    next => rfl
  rw [← e, join, level_finished hh hm hq, empty, add_zero] at hit
  exact zero_ne_one hit

theorem level_filtered (hh : 3 ∣ h) (hm : h ∣ m) (hq : q = 2*m+1)
    (hp : q.Prime) (K : ℕ) :
    through (level (h*q) q) K = through (level h q) K := by
  apply sum_congr rfl
  intro j _
  by_cases d : q ∣ j
  · obtain ⟨z, rfl⟩ := d
    rw [Nat.mul_comm q z, level_formula hh hm hq (i := z) (b := 0) (by omega) (by omega)]
    have no := Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.dvd_mul_left q h) (Nat.dvd_mul_left q z)
    simp [level, unitAt, no]
  · simp [level, unitAt, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd, d]

/-- Endpoint-inclusive version, restoring positions divisible by q.
This is the identity for the two tests on the h-units alone. -/
theorem restored_tests {D : ℕ} (h2 : 2<h) (hh : 3 ∣ h) (hq : q = 2*D*h+1)
    (hq8 : q%8 = 3) (K : ℕ) (mass : C h K = C h (K/q))
    (level3 : through (level h q) K = 1) :
    first h q ((3*q+1)/2) K = second h q K := by
  have hm : h ∣ D*h := dvd_mul_left h D
  rw [mul_assoc] at hq
  exact equal_tests h2 hh hm hq (by omega) (by omega) K mass
    (level_cut hh hm hq K level3)

/-- Contradiction from the three arithmetic inputs at hq, in the
unrestored convention where every position must be coprime to hq.
No bound on K is needed. -/
theorem return_contradiction {D : ℕ} (h2 : 2<h) (hh : 3 ∣ h)
    (hq : q = 2*D*h+1) (hq8 : q%8 = 3) (hp : q.Prime) (K : ℕ)
    (mass : C (h*q) K = 0) (level3 : through (level (h*q) q) K = 1)
    (different : first (h*q) q ((3*q+1)/2) K ≠ second (h*q) q K) : False := by
  have hm : h ∣ D*h := dvd_mul_left h D
  rw [mul_assoc] at hq
  rw [level_filtered hh hm hq hp] at level3
  exact filtered_contradiction h2 hh hm hq (by omega) (by omega) hp K mass
    (level_cut hh hm hq K level3) different

def qTest (h q K r : ℕ) : Bit :=
  ∑ j ∈ range (K+1), unitAt h j * (S q j r : Bit)

def pairedTest (h q K r : ℕ) : Bit :=
  ∑ j ∈ range (K+1), unitAt h j * ((S (3*q) j r + S 3 j r : ℕ) : Bit)

/-- Directly in the notation of the three targets (5), with the
retained level-3 equation at 4q+1 supplying the cutoff restriction. -/
theorem three_targets {D : ℕ} (h2 : 2<h) (hh : 3 ∣ h)
    (hq : q = 2*D*h+1) (hq8 : q%8 = 3) (K : ℕ)
    (mass : C h K = C h (K/q))
    (level3 : pairedTest h q K (4*q+1) = 1)
    (target1 : qTest h q K (q+2) = 1)
    (target2 : qTest h q K ((3*q+1)/2) = 1)
    (target3 : pairedTest h q K ((3*q+1)/2) = 1) : False := by
  have sum (v : ℕ) : first h q v K = qTest h q K v + pairedTest h q K v := by
    unfold first qTest pairedTest
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [triple, Nat.add_assoc, Nat.cast_add, mul_add]
  have eq := restored_tests h2 hh hq hq8 K mass level3
  rw [sum, target2, target3, twice] at eq
  exact zero_ne_one (eq.trans target1)

#print axioms triple_floor
#print axioms other_floor
#print axioms all_cutoffs
#print axioms equal_tests
#print axioms level_formula
#print axioms level_cut
#print axioms restored_tests
#print axioms return_contradiction
#print axioms three_targets
end FirstPrimes.ReturnBlocks
