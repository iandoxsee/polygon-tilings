import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Int.Interval
import PeriodSwitch
import Mathlib.Algebra.Module.Submodule.LinearMap
import FirstPrimes.Transfer

/-! Complete finite part of the full-rank return criterion. The remaining
arithmetic assumptions are exposed at the end of the file. Ian Doxsee used
Astra 6.3 extensively. ChatGPT and Codex assisted with formalization. -/
namespace FirstPrimes.FullReturn
open FirstPrimes.PeriodSwitch
open scoped Classical
noncomputable section
variable {q a : ℕ}

def half (q : ℕ) := (q-1)/2

def cut (q k : ℕ) := min (k%q) (q-1-k%q)

theorem split_ineq {q r d x : ℤ} (p : 0 < q) (lo : 0 ≤ r) (hi : r < q)
    (xl : 0 < x) (xh : x < q) (v : ℤ) :
    (|x+q*v| ≤ r+q*d) ↔
    (v < d ∨ (v=d ∧ x ≤ r)) ∧ (-v ≤ d ∨ (-v=d+1 ∧ q ≤ x+r)) := by
  rw [abs_le, and_comm]
  constructor
  · intro h
    constructor
    · by_cases hd : v ≤ d
      · rcases lt_or_eq_of_le hd with h'|h'
        · exact Or.inl h'
        · subst v; exact Or.inr ⟨rfl,by linarith⟩
      · have hh := mul_le_mul_of_nonneg_left (show d+1 ≤ v by omega) p.le
        linarith
    · by_cases hd : -v ≤ d
      · exact Or.inl hd
      · by_cases he : -v = d+1
        · right
          have t : v = -(d+1) := by omega
          rw [t] at h
          exact ⟨he,by linarith⟩
        · have hh := mul_le_mul_of_nonneg_left (show d+2 ≤ -v by omega) p.le
          linarith
  · rintro ⟨hh,ht⟩
    constructor
    · rcases hh with h|⟨h,h'⟩
      · have h'' := mul_le_mul_of_nonneg_left (show v+1 ≤ d by omega) p.le
        linarith
      · subst v; linarith
    · rcases ht with h|⟨h,h'⟩
      · have h'' := mul_le_mul_of_nonneg_left h p.le
        linarith
      · have t : v = -(d+1) := by omega
        rw [t]
        linarith

/-- On the positive half there is just one possible switch, even if the
cutoff is a multiple of q. The two signs yield complementary candidates. -/
theorem same_side (p : 0 < q) (k : ℕ) {x y : ℤ}
    (xl : 0 < x) (xh : x ≤ half q) (yl : 0 < y) (yh : y ≤ half q)
    (same : x ≤ cut q k ↔ y ≤ cut q k) (v : ℤ) :
    (|x+q*v| ≤ (k:ℤ)) ↔ (|y+q*v| ≤ (k:ℤ)) := by
  have r := Nat.mod_lt k p
  have kd : (k:ℤ) = (k%q : ℕ) + (q:ℤ)*(↑(k/q : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mod_add_div k q).symm
  unfold half at xh yh
  have eq (z : ℤ) := split_ineq (x:=z) (d:=(↑(k/q : ℕ):ℤ)) (q:=(q:ℤ)) (r:=(↑(k%q : ℕ):ℤ))
    (by omega) (by omega) (by omega)
  rw [kd, eq x xl (by omega),eq y yl (by omega)]
  unfold cut at same
  omega

def shifts (q k : ℕ) (x : ℤ) : Finset ℤ :=
  (Finset.Icc (-(k:ℤ)-1) (k:ℤ)).filter (fun v => |x+q*v| ≤ (k:ℤ))

theorem shifts_exact (p : 0 < q) (k : ℕ) {x : ℤ}
    (xl : 0 < x) (xh : x ≤ half q) (v : ℤ) :
    v ∈ shifts q k x ↔ |x+q*v| ≤ (k:ℤ) := by
  rw [shifts, Finset.mem_filter,Finset.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  unfold half at xh
  rw [abs_le] at h
  have hq : (1:ℤ) ≤ q := by omega
  have kn : 0 ≤ (k:ℤ) := by omega
  have kq := mul_le_mul_of_nonneg_right hq kn
  have xq : x < q := by omega
  constructor
  · by_contra! he
    have t := mul_le_mul_of_nonneg_left he.le (show 0 ≤ (q:ℤ) by omega)
    linarith
  · by_contra! he
    have t := mul_le_mul_of_nonneg_left he.le (show 0 ≤ (q:ℤ) by omega)
    linarith

theorem same_shifts (p : 0 < q) (k : ℕ) {x y : ℤ}
    (xl : 0 < x) (xh : x ≤ half q) (yl : 0 < y) (yh : y ≤ half q)
    (same : x ≤ cut q k ↔ y ≤ cut q k) : shifts q k x = shifts q k y := by
  ext v
  rw [shifts_exact p k xl xh, shifts_exact p k yl yh]
  exact same_side p k xl xh yl yh same v


def B (a q k : ℕ) (x : ℤ) : ZMod 2 :=
  ∑ v ∈ shifts q k x, if (x+q*v).natAbs.gcd a = 1 then 1 else 0

def Room (q a l : ℕ) :=
  (2*(a-1) < half q ∧ cut q l = 0) ∨ 3*(a-1) < half q

theorem room_lemma {l : ℕ} (big : 3 ≤ a)
    (size : (4*a-1 ≤ q ∧ l = 0) ∨ 6*a-3 ≤ q) : Room q a l := by
  unfold Room half
  rcases size with ⟨s,rfl⟩|s
  · exact Or.inl ⟨by omega,by simp [cut]⟩
  · omega

theorem run {l : ℕ} (big : 3 ≤ a) (room : Room q a l) (k : ℕ) :
    ∃ y : ℤ, 0 < y ∧ y + a ≤ (half q : ℤ) + 1 ∧
      (cut q k < y ∨ y + a ≤ (cut q k : ℤ) + 1) ∧
      (cut q l < y ∨ y + a ≤ (cut q l : ℤ) + 1) := by
  unfold Room at room
  have ck : cut q k ≤ half q := by unfold cut half; omega
  have cl : cut q l ≤ half q := by unfold cut half; omega
  by_cases first : a ≤ min (cut q k) (cut q l)
  · exact ⟨1, by omega⟩
  by_cases mid : min (cut q k) (cut q l)+a ≤ max (cut q k) (cut q l)
  · exact ⟨(min (cut q k) (cut q l) : ℕ) + (1:ℤ), by omega⟩
  exact ⟨(max (cut q k) (cut q l) : ℕ) + (1:ℤ), by omega⟩

theorem no_all {k l : ℕ} (big : 3 ≤ a) (odd : Odd a) (room : Room q a l)
    (all : ∀ x : ℤ, 0 < x → x ≤ half q → B a q k x + B a q l x = 1) : False := by
  letI : NeZero a := ⟨by omega⟩
  obtain ⟨y,yl,yh,yk,yr⟩ := run big room k
  have p : 0 < q := by unfold half at yh; omega
  apply no_run big odd ((shifts q k y).disjSum (shifts q l y))
    (Sum.elim (fun v => q*v) (fun v => q*v)) y
  intro x xl xh
  have hx := all x (by omega) (by omega)
  unfold B at hx
  rw [same_shifts p k (by omega : 0 < x) (by omega) yl (by omega) (by omega),
    same_shifts p l (by omega : 0 < x) (by omega) yl (by omega) (by omega)] at hx
  rw [Finset.sum_disjSum]
  exact hx

abbrev Vector (q : ℕ) := Fin (half q) → ZMod 2

def test (Y v : Vector q) : ZMod 2 := ∑ i, (Y i + 1) * v i

theorem span_test (Y : Vector q) (s : Set (Vector q)) (orth : ∀ v ∈ s, test Y v = 0)
    (v : Vector q) (hv : v ∈ Submodule.span (ZMod 2) s) : test Y v = 0 := by
  induction hv using Submodule.span_induction with
  | mem v h => exact orth v h
  | zero => simp [test]
  | add x y _ _ hx hy =>
    simp only [test, Pi.add_apply, mul_add,Finset.sum_add_distrib] at *
    rw [hx,hy,add_zero]
  | smul c x _ hx =>
    unfold test at *
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c, ← Finset.mul_sum]
    rw [hx,mul_zero]

theorem full_ones (Y : Vector q) (s : Set (Vector q)) (orth : ∀ v ∈ s, test Y v = 0)
    (full : Submodule.span (ZMod 2) s = ⊤) (j : Fin (half q)) : Y j = 1 := by
  have h := span_test Y s orth (fun i => if i=j then 1 else 0) (by rw [full]; trivial)
  simp [test] at h
  exact add_right_cancel (h.trans (CharTwo.add_self_eq_zero 1).symm)

def projected (a q k l : ℕ) : Vector q :=
  fun i => B a q k (i.val + (1:ℤ)) + B a q l (i.val + (1:ℤ))

theorem obstruction {k l : ℕ} (big : 3 ≤ a) (odd : Odd a) (room : Room q a l)
    (s : Set (Vector q)) (full : Submodule.span (ZMod 2) s = ⊤)
    (orth : ∀ v ∈ s, test (projected a q k l) v = 0) : False := by
  apply no_all (k:=k) big odd room
  intro x xl xh
  let j : Fin (half q) := ⟨x.toNat-1,by omega⟩
  have f := full_ones _ s orth full j
  unfold projected at f
  have xj : (j.val : ℤ) + 1 = x := by unfold j; simp; omega
  rwa [xj] at f

section Arithmetic
variable [Fact q.Prime]

omit [Fact q.Prime] in
theorem square_congruences {C d z : ℤ} (eq : C = d*z^2)
    (low : (C : ZMod 4) = 1) : (d : ZMod 4) = 1 := by
  have tiny : ∀ u v : ZMod 4, u*v^2 = 1 → u = 1 := by decide
  apply tiny _ (z : ZMod 4)
  simpa [eq] using low

omit [Fact q.Prime] in
theorem square_eight {C d z : ℤ} (eq : C = d*z^2)
    (high : (C : ZMod 8) = 1) : (d : ZMod 8) = 1 := by
  have tiny : ∀ u v : ZMod 8, u*v^2 = 1 → u = 1 := by decide
  apply tiny _ (z : ZMod 8)
  simpa [eq] using high

theorem minus_one_pos (h : q%4 = 1) : legendreSym q (-1) = 1 := by
  rw [legendreSym.eq_one_iff q (by simp : ((-1:ℤ) : ZMod q) ≠ 0)]
  simpa using (ZMod.exists_sq_eq_neg_one_iff (p:=q)).mpr (by omega)

theorem minus_one_neg (h : q%4 = 3) : legendreSym q (-1) = -1 := by
  rw [legendreSym.eq_neg_one_iff]
  simp [ZMod.exists_sq_eq_neg_one_iff,h]

/- Removing a square at a prime that sees the full value as a nonzero square. -/
omit [Fact q.Prime] in
theorem drop_square {r : ℕ} [Fact r.Prime] {C d z : ℤ}
    (eq : C=d*z^2) (good : legendreSym r C = 1) : legendreSym r d = 1 := by
  have hz : (z : ZMod r) ≠ 0 := by
    intro h
    have bad : legendreSym r C = 0 :=
      (legendreSym.eq_zero_iff r C).mpr (by simp [eq,h])
    exact zero_ne_one (bad.symm.trans good)
  rwa [eq,legendreSym.mul,legendreSym.sq_one' r hz,mul_one] at good

theorem odd_flip (nq : q ≠ 2) {r : ℕ} [Fact r.Prime] (nr : r ≠ 2) {d : ℤ}
    (sign : d=q ∨ d = -(q:ℤ)) (low : (d : ZMod 4)=1) (good : legendreSym r d = 1) :
    legendreSym q r = 1 := by
  rcases sign with rfl|rfl
  · have h : q%4 = 1 := by
      rw [Int.cast_natCast] at low
      rw [← ZMod.val_natCast,low]; rfl
    rw [legendreSym.quadratic_reciprocity_one_mod_four h nr] at good
    exact good
  · have h : q%4 = 3 := by
      rw [Int.cast_neg, Int.cast_natCast,neg_eq_iff_eq_neg] at low
      rw [← ZMod.val_natCast,low]; rfl
    have odd := (show r.Prime from Fact.out).eq_two_or_odd.resolve_left nr
    rw [show -(q:ℤ) = -1 * q by ring,legendreSym.mul] at good
    rcases (show r%4=1 ∨ r%4=3 by omega) with hr|hr
    · rw [minus_one_pos hr,one_mul] at good
      rwa [legendreSym.quadratic_reciprocity_one_mod_four hr nq]
    · rw [minus_one_neg hr,neg_one_mul] at good
      rwa [legendreSym.quadratic_reciprocity_three_mod_four hr h]

theorem two_flip (nq : q ≠ 2) {d : ℤ} (sign : d=q ∨ d = -(q:ℤ))
    (high : (d : ZMod 8)=1) : legendreSym q 2 = 1 := by
  have aux : q%8=1 ∨ q%8=7 := by
    rcases sign with rfl|rfl
    · rw [Int.cast_natCast] at high
      left; rw [← ZMod.val_natCast,high]; rfl
    · rw [Int.cast_neg, Int.cast_natCast,neg_eq_iff_eq_neg] at high
      right; rw [← ZMod.val_natCast,high]; rfl
  have hn : ((2:ℤ):ZMod q) ≠ 0 := by
    rw [Int.cast_ofNat]
    exact_mod_cast (show (↑(2:ℕ) : ZMod q) ≠ 0 from fun hh =>
      (show q.Prime from Fact.out).two_le.not_gt (by
        have hd := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp hh)
        omega))
  rw [legendreSym.eq_one_iff q hn,Int.cast_ofNat]
  exact (ZMod.exists_sq_eq_two_iff nq).mpr aux

theorem factor_character {N : ℕ} (pos : 0 < N)
    (good : ∀ (r : ℕ) [Fact r.Prime], r ∣ N → legendreSym q r = 1) :
    legendreSym q N = 1 := by
  induction N using Nat.recOnMul with
  | zero => omega
  | one => simp
  | prime r hr =>
    letI : Fact r.Prime := ⟨hr⟩
    exact good r (dvd_refl r)
  | mul u v hu hv =>
    have up : 0 < u := Nat.pos_of_ne_zero (fun h => by simp [h] at pos)
    have vp : 0 < v := Nat.pos_of_ne_zero (fun h => by simp [h] at pos)
    rw [Nat.cast_mul,legendreSym.mul,hu up (fun r _ h => good r (dvd_mul_of_dvd_left h v)),
      hv vp (fun r _ h => good r (dvd_mul_of_dvd_right h u)),one_mul]

/-- What is needed from the cyclotomic factor under failure, where N is
minus the discriminant. The high congruence is used only at 2 or in the
presence of a nonzero second cutoff. -/
def SquareInput (q N l : ℕ) : Prop :=
  ∃ C d z : ℤ, (d = q ∨ d = -(q:ℤ)) ∧ C=d*z^2 ∧
    (C : ZMod 4)=1 ∧ ((2 ∣ N ∨ l ≠ 0) → (C : ZMod 8)=1) ∧
    ∀ (r : ℕ) [Fact r.Prime], r ≠ 2 → r ∣ N → legendreSym r C = 1

theorem discriminant_character (nq : q ≠ 2) {N l : ℕ} (np : 0 < N)
    (sq : SquareInput q N l) : legendreSym q (-(N:ℤ)) = legendreSym q (-1) := by
  obtain ⟨C,d,z,sign,eq,low,high,good⟩ := sq
  have pos : legendreSym q N = 1 := by
    apply factor_character np
    intro r hr hd
    by_cases h : r=2
    · subst r
      rw [Nat.cast_ofNat]
      exact two_flip nq sign (square_eight eq (high (.inl hd)))
    · exact odd_flip nq h sign (square_congruences eq low)
        (drop_square eq (good r h hd))
  rw [show -(N:ℤ) = -1 * N by ring,legendreSym.mul,pos,mul_one]

omit [Fact q.Prime] in
theorem combine_size {s l : ℕ} (odd : Odd a) (pos : 0 < s) (ad : a ∣ s)
    (four : (s : ZMod 4)=0) (eight : l ≠ 0 → (s : ZMod 8)=0) :
    (4*a ≤ s ∧ l=0) ∨ 8*a ≤ s := by
  have cp := Nat.coprime_two_left.mpr odd
  by_cases hl : l = 0
  · left
    refine ⟨Nat.le_of_dvd pos ?_,hl⟩
    exact (cp.pow_left 2).mul_dvd_of_dvd_of_dvd
      ((ZMod.natCast_eq_zero_iff _ _).mp four) ad
  · right
    exact Nat.le_of_dvd pos ((cp.pow_left 3).mul_dvd_of_dvd_of_dvd
      ((ZMod.natCast_eq_zero_iff _ _).mp (eight hl)) ad)

theorem room_from_square {N l : ℕ} (np : 0 < N) (nq : q ≠ 2) (odd : Odd a) (big : 3 ≤ a)
    (order : (a:ℤ) ∣ (q:ℤ) - legendreSym q (-(N:ℤ)))
    (sq : SquareInput q N l) : Room q a l := by
  rw [discriminant_character nq np sq] at order
  obtain ⟨C,d,z,sign,eq,low,high,_⟩ := sq
  have lo := square_congruences eq low
  have hi := fun (h : l ≠ 0) => square_eight eq (high (.inr h))
  have qp := (show q.Prime from Fact.out).two_le
  apply room_lemma big
  rcases sign with rfl|rfl
  · rw [Int.cast_natCast] at lo
    have m : q%4=1 := by rw [← ZMod.val_natCast,lo];rfl
    rw [minus_one_pos m, ← Nat.cast_one (R:=ℤ), ← Nat.cast_sub (by omega : 1 ≤ q),
      Int.natCast_dvd_natCast] at order
    have h := combine_size (l:=l) odd (by omega) order
      (by rw [Nat.cast_sub (by omega),lo,Nat.cast_one,sub_self])
      (fun hn => by
        have t := hi hn
        rw [Int.cast_natCast] at t
        rw [Nat.cast_sub (by omega),t,Nat.cast_one,sub_self])
    omega
  · rw [Int.cast_neg,Int.cast_natCast,neg_eq_iff_eq_neg] at lo
    have m : q%4=3 := by rw [← ZMod.val_natCast,lo];rfl
    rw [minus_one_neg m,sub_neg_eq_add, ← Nat.cast_one (R:=ℤ), ← Nat.cast_add,
      Int.natCast_dvd_natCast] at order
    have h := combine_size (l:=l) odd (by omega) order
      (by rw [Nat.cast_add,lo,Nat.cast_one,neg_add_cancel])
      (fun hn => by
        have t := hi hn
        rw [Int.cast_neg,Int.cast_natCast,neg_eq_iff_eq_neg] at t
        rw [Nat.cast_add,t,Nat.cast_one,neg_add_cancel])
    omega
end Arithmetic

/-- A row is the sign of a sine unit of odd multiplier r at all embeddings,
translated by x. Positions are 1 through (q-1)/2. -/
def row (q x r : ℕ) : Vector q :=
  fun i => (((r*x*(i.val+1)/q + x*(i.val+1)/q : ℕ)) : ZMod 2)

def signatures (q : ℕ) : Set (Vector q) :=
  {v | ∃ x r : ℕ, x.Coprime q ∧ r.Coprime q ∧ Odd r ∧ v = row q x r}

def fullRank (q : ℕ) := Submodule.span (ZMod 2) (signatures q) = ⊤

open FirstPrimes.Lucas

theorem two_needs_odd {P Q : ℤ} {N : ℕ} (disc : (N : ℤ) = 4*Q-P^2)
    (cop : IsCoprime P Q) (dv : 2 ∣ N) : Odd Q := by
  obtain ⟨m,hm⟩ := dv
  have hp : 2 ∣ P^2 := by
    rw [hm,Nat.cast_mul,Nat.cast_ofNat] at disc
    exact ⟨2*Q - m, by linarith⟩
  have h := (show Prime (2:ℤ) from Int.prime_two).dvd_of_dvd_pow hp
  obtain ⟨u,v,huv⟩ := cop
  obtain ⟨j,hj⟩ := h
  rw [hj] at huv
  by_contra hn
  have hq : Even Q := by exact Int.not_odd_iff_even.mp hn
  obtain ⟨k,hk⟩ := hq
  rw [hk] at huv
  have : (2:ℤ) ∣ 1 := ⟨u*j + v*k, by linarith⟩
  omega

/-- Conditional arithmetic hypotheses. These include the square class and
congruences of the cyclotomic factor and the projected comparison against
each sine unit. They do not include rank, any bound on q, any constraint on
the first cutoff, or a bound on the exponent. -/
def FailureData (P Q : ℤ) (H q a N : ℕ) : Prop :=
  ∀ b : ℕ, 1 ≤ b → (¬ ∃ p, OddAt P (-Q) p (H*q^b)) →
    ∃ (C d z : ℤ) (k l : ℕ),
      (d = q ∨ d = -(q:ℤ)) ∧ C=d*z^2 ∧
      (C : ZMod 4) = 1 ∧ (Odd Q → (C : ZMod 8)=1) ∧
      (l ≠ 0 → Odd Q) ∧
      (∀ (r : ℕ) [Fact r.Prime], r ≠ 2 → r ∣ N → legendreSym r C = 1) ∧
      (∀ (x r : ℕ), x.Coprime q → r.Coprime q → Odd r →
         test (projected a q k l) (row q x r) = 0)

theorem all_powers {P Q : ℤ} {H N : ℕ} [Fact q.Prime]
    (cop : IsCoprime P Q) (np : 0 < N) (disc : (N : ℤ) = 4*Q-P^2)
    (nq : q ≠ 2) (odd : Odd a) (big : 3 ≤ a) (ad : a ∣ H)
    (order : (H:ℤ) ∣ (q:ℤ) - legendreSym q (P^2 - 4*Q))
    (rank : fullRank q) (arith : FailureData P Q H q a N) :
    ∀ b : ℕ, 1 ≤ b → ∃ p, OddAt P (-Q) p (H*q^b) := by
  intro b hb
  by_contra h
  obtain ⟨C,d,z,k,l,sign,eq,low,high,ref,good,comparison⟩ := arith b hb h
  have sq : SquareInput q N l := by
    refine ⟨C,d,z,sign,eq,low,?_,good⟩
    intro hx
    exact high (hx.elim (two_needs_odd disc cop) ref)
  rw [show P^2 - 4*Q = -(N:ℤ) by linarith] at order
  have room := room_from_square np nq odd big
    (dvd_trans (Int.natCast_dvd_natCast.mpr ad) order) sq
  apply obstruction (k:=k) big odd room (signatures q) rank
  rintro _ ⟨x,r,cx,cr,hr,rfl⟩
  exact comparison x r cx cr hr
#print axioms split_ineq
#print axioms same_side
#print axioms shifts_exact
#print axioms same_shifts
#print axioms room_lemma
#print axioms run
#print axioms no_all
#print axioms span_test
#print axioms full_ones
#print axioms obstruction
#print axioms square_congruences
#print axioms square_eight
#print axioms minus_one_pos
#print axioms minus_one_neg
#print axioms drop_square
#print axioms odd_flip
#print axioms two_flip
#print axioms factor_character
#print axioms discriminant_character
#print axioms combine_size
#print axioms room_from_square
#print axioms two_needs_odd
#print axioms all_powers
end
end FirstPrimes.FullReturn
