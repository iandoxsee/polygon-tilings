import PairCore
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-! A sound binary row eliminator for the simultaneous divisor test.
One word per left side and one per list of possible targets. A zero
left side gives a contradiction in each marked target column. -/
namespace FirstPrimes.PairSpan
open Finset
abbrev Bit := ZMod 2
private theorem pack_step (f : ℕ → Bool) (i n : ℕ) :
    packFrom f i (n+1) = Nat.bit (f i) (packFrom f (i+1) n) := by
  rw [packFrom]
  cases f i <;> simp [Nat.bit,two_mul]

theorem packedFrom (f : ℕ → Bool) (i : ℕ) {j n : ℕ} (hj : j < n) :
    (packFrom f i n).testBit j = f (i+j) := by
  induction n generalizing j i with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rw [pack_step,Nat.testBit_bit_zero,Nat.add_zero]
    | succ j =>
      rw [pack_step,Nat.testBit_bit_succ,ih _ (Nat.lt_of_succ_lt_succ hj)]
      congr 1
      omega

theorem packed (f : ℕ → Bool) {j n : ℕ} (hj : j < n) :
    (pack f n).testBit j = f j := by
  simpa [pack] using packedFrom f 0 hj

def digit (w j : ℕ) : Bit := ((w.testBit j).toNat : Bit)

theorem digit_xor (w v j : ℕ) : digit (w ^^^ v) j = digit w j + digit v j := by
  unfold digit
  rw [Nat.testBit_xor]
  cases w.testBit j <;> cases v.testBit j <;> decide

def Holds (m l : ℕ) (x : ℕ → Bit) (r : Row) : Prop :=
  (∑ j ∈ range m, digit r.1 j * x j) = digit r.2 l

variable {m l : ℕ} {x : ℕ → Bit} {p r : Row}

theorem cancel_ok (hp : Holds m l x p) (hr : Holds m l x r) :
    Holds m l x (cancel p r) := by
  unfold cancel
  split
  · unfold Holds at *
    simp only [digit_xor,add_mul,sum_add_distrib,hr,hp]
  · exact hr

theorem reject_ok (fuel : ℕ) (rows : List Row) (fit : ∀ r ∈ rows, Holds m l x r) :
    ∀ w ∈ reject fuel rows, w.testBit l = false := by
  induction fuel generalizing rows with
  | zero => simp [reject]
  | succ n ih =>
    cases rows with
    | nil => simp [reject]
    | cons p rs =>
      obtain ⟨hp,hr⟩ := List.forall_mem_cons.mp fit
      rw [reject]
      split
      · rename_i hz
        refine List.forall_mem_cons.mpr ⟨?_,ih rs hr⟩
        cases h : p.2.testBit l with
        | false => rfl
        | true =>
          unfold Holds at hp
          simp [digit,hz,h] at hp
      · apply ih
        intro r h
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
        exact cancel_ok hp (hr s hs)

def Fits (p s a l : ℕ) (x : ℕ → Bit) : Prop :=
  ∀ t ∈ tests p s, (∑ j ∈ range (p*s),
    if j.gcd (p*s) = 1 then (entry a j t : Bit) * x j else 0) = (target p s l t : Bit)

private theorem bit_cast (a : ℕ) : (((a%2 == 1).toNat : ℕ) : Bit) = a := by
  rw [← ZMod.natCast_mod a 2]
  have h : a%2=0 ∨ a%2=1 := by omega
  rcases h with h|h <;> rw [h] <;> decide

theorem excluded_of_check {p s a l : ℕ} (yes : check p s = true) (ha : a < p*s)
    (hl : l ≤ p*s) (hc : code (p*s) l = true) (x : ℕ → Bit) : ¬ Fits p s a l x := by
  intro fit
  have h := List.all_eq_true.mp yes a (List.mem_range.mpr ha)
  have g := List.all_eq_true.mp h l (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),hc⟩)
  obtain ⟨w,hw,he⟩ := List.any_eq_true.mp g
  have valid : ∀ r ∈ rowsAt (p*s) a (build p s), Holds (p*s) l x r := by
    intro r hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    change (∑ j ∈ range (p*s), digit (lhs (p*s) a t) j * x j) = digit (rhs p s t) l
    unfold digit lhs rhs
    rw [packed _ (show l < p*s+1 by omega),bit_cast,← fit t ht]
    apply sum_congr rfl
    intro j hj
    rw [packed _ (mem_range.mp hj)]
    by_cases hcop : j.gcd (p*s) = 1
    · simp only [hcop,beq_self_eq_true,Bool.true_and,bit_cast,if_true]
    · simp [hcop,show (j.gcd (p*s) == 1) = false by simpa using hcop]
  have bad := reject_ok _ _ valid w hw
  simp [he] at bad

#print axioms excluded_of_check
end FirstPrimes.PairSpan
