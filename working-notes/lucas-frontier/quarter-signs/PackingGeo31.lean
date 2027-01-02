import Geometry29
import Mathlib.Data.Nat.ModEq

namespace Granville.Geometry31
open Finset

variable {n r a b D : ℕ} {T A E : Finset ℕ} {allowed : ℕ → Prop}

/-- A multiplier that gives a negative sign at a, followed by D positive signs. -/
def Separates (n D a r : ℕ) : Prop :=
  n < r*a % (2*n) ∧ 2*n < r*a % (2*n) + r % (2*n) ∧
    r % (2*n) * D < n

lemma following (h : Separates n D a r) (l : a < b) (u : b ≤ a+D) :
    r*b % (2*n) < n := by
  obtain ⟨_,hi,lo⟩ := h
  let y := r*a % (2*n)
  let s := r % (2*n)
  have hp : 0 < 2*n := by omega
  have ym : y < 2*n := Nat.mod_lt _ hp
  have f : y+s*(b-a) ≡ r*b [MOD 2*n] := by
    rw [show r*b = r*a+r*(b-a) by rw [← mul_add,Nat.add_sub_of_le l.le]]
    exact (Nat.mod_modEq _ _).add ((Nat.mod_modEq _ _).mul_right _)
  have lo' : s*(b-a) < n := (Nat.mul_le_mul_left _ (show b-a ≤ D by omega)).trans_lt lo
  have hi' : 2*n < y+s*(b-a) :=
    hi.trans_le (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _)
  have g := f.symm
  change r*b % (2*n) = (y+s*(b-a))%(2*n) at g
  rw [g,Nat.mod_eq_sub_mod hi'.le,Nat.mod_eq_of_lt (by omega)]
  omega

/-- Two equal prefix signatures cannot start at close labels when the
first label admits a separator. A is the set of all primitive labels. -/
theorem gap (ha : a ∈ A) (lt : a < b) (h : Separates n D a r)
    (par : ((A.filter fun i => a ≤ i ∧ i < b ∧ n < r*i % (2*n))).card % 2 = 0) :
    a+D < b := by
  by_contra! bd
  have eq : (A.filter fun i => a ≤ i ∧ i < b ∧ n < r*i % (2*n)) = {a} := by
    ext i
    rw [mem_filter,mem_singleton]
    refine ⟨fun ⟨_,il,iu,x⟩ => ?_,fun e => e.symm ▸ ⟨ha,le_rfl,lt,h.1⟩⟩
    by_contra ne
    exact lt_asymm x (following h (lt_of_le_of_ne il (Ne.symm ne)) (iu.le.trans bd))
  rw [eq,card_singleton] at par
  omega

/-- Count possible cuts after removing all exceptional labels. -/
theorem packing (dp : 0 < D) (sub : T ⊆ A) (cap : ∀ a ∈ T, a ≤ n)
    (supply : ∀ a ∈ T, a ∉ E → ∃ r, allowed r ∧ Separates n D a r)
    (even : ∀ a ∈ T, ∀ b ∈ T, a < b → ∀ r, allowed r →
      (A.filter fun i => a ≤ i ∧ i < b ∧ n < r*i % (2*n)).card % 2 = 0) :
    T.card ≤ E.card + (n/D+1) := by
  have spaced (a : ℕ) (ha : a ∈ T \ E) (b : ℕ) (hb : b ∈ T \ E) (lt : a < b) :
      a / D < b / D := by
    obtain ⟨ha,ne⟩ := mem_sdiff.mp ha
    have hb := (mem_sdiff.mp hb).1
    obtain ⟨r,ok,h⟩ := supply a ha ne
    have g := gap (sub ha) lt h (even a ha b hb lt r ok)
    apply (Nat.le_div_iff_mul_le dp).mpr
    rw [Nat.succ_mul]
    exact (Nat.add_le_add_right (Nat.div_mul_le_self a D) D).trans g.le
  have le : (T \ E).card ≤ n/D+1 := by
    rw [← card_range (n/D+1)]
    apply card_le_card_of_injOn (fun a => a/D)
    · intro a ha
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (cap a (mem_sdiff.mp ha).1)))
    · intro a ha b hb eq
      rcases lt_trichotomy a b with l|l|l
      · exact False.elim ((spaced a ha b hb l).ne eq)
      · exact l
      exact False.elim ((spaced b hb a ha l).ne eq.symm)
  have u := card_le_card (show T ⊆ (T \ E) ∪ E by
    intro a h
    by_cases h' : a ∈ E
    · exact mem_union_right _ h'
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,h'⟩))
  have v := card_union_le (T \ E) E
  omega

#print axioms packing
end Granville.Geometry31

namespace Granville.Geometry31
open Finset

variable {n D a i r : ℕ} {A T E : Finset ℕ} {allowed : ℕ → ℕ → Prop}

/-- At the translated multiplier the whole block has positive sign. -/
def PositiveBlock (n D a r : ℕ) : Prop :=
  r*a % (2*n) + (r % (2*n))*D < n

lemma noNegative (h : PositiveBlock n D a r) (l : a ≤ i) (u : i ≤ a+D) :
    r*i % (2*n) < n := by
  have f : r*a%(2*n) + (r%(2*n))*(i-a) ≡ r*i [MOD 2*n] := by
    rw [show r*i = r*a+r*(i-a) by rw [← mul_add,Nat.add_sub_of_le l]]
    exact (Nat.mod_modEq _ _).add ((Nat.mod_modEq _ _).mul_right _)
  have c : r*a%(2*n)+(r%(2*n))*(i-a) < n :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show i-a ≤ D by omega)) _).trans_lt h
  change _ % (2*n) = _ at f
  rw [← f,Nat.mod_eq_of_lt (show r*a%(2*n)+(r%(2*n))*(i-a) < 2*n by omega)]
  exact c

theorem pairedPacking (dp : 0 < D) (sub : T ⊆ A) (cap : ∀ a ∈ T, a ≤ n)
    (supply : ∀ a ∈ T, a ∉ E →
      ∃ r s, allowed r s ∧ Separates n D a r ∧ PositiveBlock n D a s)
    (same : ∀ a ∈ T, ∀ b ∈ T, a < b → ∀ r s, allowed r s →
      (A.filter fun i => a ≤ i ∧ i < b ∧ n < r*i % (2*n)).card % 2 =
      (A.filter fun i => a ≤ i ∧ i < b ∧ n < s*i % (2*n)).card % 2) :
    T.card ≤ E.card + (n/D+1) := by
  have spaced (a : ℕ) (ha : a ∈ T \ E) (b : ℕ) (hb : b ∈ T \ E) (lt : a < b) :
      a / D < b / D := by
    obtain ⟨ha,ne⟩ := mem_sdiff.mp ha
    have hb := (mem_sdiff.mp hb).1
    obtain ⟨r,s,ok,h,k⟩ := supply a ha ne
    have g : a+D < b := by
      by_contra! bd
      have e : (A.filter fun i => a ≤ i ∧ i < b ∧ n < s*i % (2*n)) = ∅ := by
        ext i
        simp only [mem_filter,notMem_empty,iff_false]
        exact fun ⟨_,l,u,t⟩ => lt_asymm t (noNegative k l (u.le.trans bd))
      have p := same a ha b hb lt r s ok
      rw [e,card_empty] at p
      exact (gap (sub ha) lt h p).not_ge bd
    apply (Nat.le_div_iff_mul_le dp).mpr
    rw [Nat.succ_mul]
    exact (Nat.add_le_add_right (Nat.div_mul_le_self a D) D).trans g.le
  have le : (T \ E).card ≤ n/D+1 := by
    rw [← card_range (n/D+1)]
    apply card_le_card_of_injOn (fun a => a/D)
    · intro a ha
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (cap a (mem_sdiff.mp ha).1)))
    · intro a ha b hb eq
      rcases lt_trichotomy a b with l|l|l
      · exact False.elim ((spaced a ha b hb l).ne eq)
      · exact l
      exact False.elim ((spaced b hb a ha l).ne eq.symm)
  have u := card_le_card (show T ⊆ (T \ E) ∪ E by
    intro a h
    by_cases h' : a ∈ E
    · exact mem_union_right _ h'
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,h'⟩))
  have v := card_union_le (T \ E) E
  omega

#print axioms pairedPacking
end Granville.Geometry31
