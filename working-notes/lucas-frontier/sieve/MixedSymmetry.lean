import Std

/-! Mixed differences of binary words. This verifies the algebraic
identities and the one-interval implication in §§1 and 4 of symmetry.md.
It assumes the periodicity, symmetry and the constancy or matching
hypotheses specified below. No lattice estimate or Lucas arithmetic is
used. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted. -/

namespace MixedSymmetry

def D (Y : Int → Bool) (x : Int) := Y x ^^ Y (x+1)

def mixed (Y : Int → Bool) (s x : Int) := D Y x ^^ D Y (x+s)

structure Rotation (Y : Int → Bool) (q j s : Int) : Prop where
  periodic : ∀ x k : Int, Y (x + k*q) = Y x
  invariant : ∀ x, Y (j*x) = Y x
  inverse : ∃ k : Int, j*s = 1 + k*q

variable {Y : Int → Bool} {q j s : Int}

theorem rotate_step (h : Rotation Y q j s) (x : Int) :
    D Y (j*x) = (Y x ^^ Y (x+s)) := by
  obtain ⟨k,hk⟩ := h.inverse
  have a := h.invariant (x+s)
  rw [Int.mul_add,hk,← Int.add_assoc,h.periodic] at a
  rw [D,h.invariant,a]

theorem mixed_identity (h : Rotation Y q j s) (x : Int) :
    mixed Y s x = (D Y (j*x) ^^ D Y (j*x+j)) := by
  have e : j*x+j = j*(x+1) := by rw [Int.mul_add,Int.mul_one]
  rw [e, rotate_step h, rotate_step h, mixed, D, D,
    show x+1+s = x+s+1 by omega]
  cases Y x <;> cases Y (x+1) <;> cases Y (x+s) <;> cases Y (x+s+1) <;> decide

theorem one_interval (h : Rotation Y q j s) (lo : Int) (n : Nat)
    (hz : ∀ i : Nat, i < n → mixed Y s (lo+i) = false)
    (t : Nat) (ht : t ≤ n) : D Y (j*(lo+t)) = D Y (j*lo) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have a := hz t ht
    rw [mixed_identity h] at a
    have b : D Y (j*(lo+t)+j) = D Y (j*(lo+t)) := by
      cases hx : D Y (j*(lo+t)+j) <;> cases hy : D Y (j*(lo+t)) <;> simp_all
    rw [show lo+((t+1:Nat):Int) = lo+t+1 by omega, Int.mul_add j (lo+t),
        Int.mul_one,b,ih (by omega)]

/-- Sum on a consecutive list, with values in the binary field. -/
def wordSum (F : Int → Bool) (x : Int) : Nat → Bool
  | 0 => false
  | n+1 => wordSum F x n ^^ F (x+n)

/-- Shifting one list by one leaves only its two endpoints. The list
may be empty. Reversing the two inputs gives the backwards version. -/
theorem endpoints (F : Int → Bool) (x : Int) (n : Nat) :
    (wordSum F x n ^^ wordSum F (x+1) n) = (F x ^^ F (x+n)) := by
  induction n with
  | zero => simp [wordSum]
  | succ n ih =>
    rw [wordSum,wordSum,show x+1+(n:Int) = x+((n+1:Nat):Int) by omega]
    have aux : ∀ a b c d e : Bool, (a ^^ b) = (c ^^ d) →
        ((a ^^ d) ^^ (b ^^ e)) = (c ^^ e) := by decide
    exact aux _ _ _ _ _ ih

theorem zero_constant (F : Int → Bool) (r : Nat) (c : Bool)
    (even : wordSum F 0 (2*r+1) = false)
    (constant : ∀ i : Nat, i < 2*r+1 → F i = c) : c = false := by
  have a (m : Nat) (hm : m ≤ 2*r+1) : wordSum F 0 m = (if m%2 = 0 then false else c) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [wordSum,Int.zero_add,constant _ hm,ih (by omega)]
      by_cases h : m%2=0
      · rw [if_pos h, if_neg (by omega : ¬(m+1)%2=0)]; cases c <;> rfl
      rw [if_neg h,if_pos (by omega : (m+1)%2=0)]; cases c <;> rfl
  rw [a _ (by omega),if_neg (by omega : ¬(2*r+1)%2=0)] at even
  exact even

/-- The matching step needed from the lattice argument is isolated in
realize. Every possible residue word value can occur against the same
right-hand value. On an odd period, even weight then forces zero. -/
theorem matched_interval (h : Rotation Y q j s) (lo : Int) (n r : Nat)
    (F : Int → Bool) (c : Bool)
    (even : wordSum F 0 (2*r+1) = false)
    (formula : ∀ i : Nat, i < n → ∃ v : Nat, v < 2*r+1 ∧ mixed Y s (lo+i) = F v)
    (realize : ∀ v : Nat, v < 2*r+1 → ∃ x : Int, F v = mixed Y s x ∧
      (D Y (j*x) ^^ D Y (j*x+j)) = c)
    (t : Nat) (ht : t ≤ n) : D Y (j*(lo+t)) = D Y (j*lo) := by
  have fixed : ∀ v : Nat, v < 2*r+1 → F v = c := by
    intro v hv
    obtain ⟨x,hx,hc⟩ := realize v hv
    rw [hx,mixed_identity h,hc]
  apply one_interval h lo n _ t ht
  intro i hi
  obtain ⟨v,hv,hf⟩ := formula i hi
  exact hf.trans ((fixed v hv).trans (zero_constant F r c even fixed))

#print axioms rotate_step
#print axioms mixed_identity
#print axioms one_interval
#print axioms endpoints
#print axioms zero_constant
#print axioms matched_interval

end MixedSymmetry
