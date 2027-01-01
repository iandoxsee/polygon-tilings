import PowerDescent
namespace Granville
open LayerPrimitive

def runPair {k : ℕ} (a b : ZMod k) : ℕ → ZMod k × ZMod k
  | 0 => (0,1)
  | j+1 => let x := runPair a b j
           (x.2, a*x.2-b*x.1)

theorem runPair_eq {k : ℕ} (P Q : ℤ) (j : ℕ) :
    runPair (P:ZMod k) Q j = ((U P Q j:ZMod k), (U P Q (j+1):ZMod k)) := by
  induction j with
  | zero => simp [runPair,U]
  | succ j h => simp only [runPair,h,recU,Int.cast_sub,Int.cast_mul]

theorem runPeriod {k : ℕ} {a b : ZMod k} {t i : ℕ}
    (e : runPair a b (i+t) = runPair a b i) (j : ℕ) :
    runPair a b (i+j+t) = runPair a b (i+j) := by
  induction j with
  | zero => simpa using e
  | succ j h =>
    rw [← add_assoc, Nat.add_right_comm _ 1, runPair, h]
    rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem local8 : ∀ (a b : ZMod 8), a.val%2=1 ∨ b.val%2=1 → runPair a b (3+24) = runPair a b 3 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem local3 : ∀ (a b : ZMod 3), a ≠ 0 ∨ b ≠ 0 → runPair a b (1+24) = runPair a b 1 := by
  decide +kernel

#print axioms local8
#print axioms local3

lemma reduce24 {k : ℕ} {a b : ZMod k} {i : ℕ}
    (e : runPair a b (i+24) = runPair a b i) (n : ℕ) (low : i ≤ n%24) :
    runPair a b n = runPair a b (n%24) := by
  have step (l : ℕ) : runPair a b (n%24 + 24*l) = runPair a b (n%24) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ, ← add_assoc]
      have h := runPeriod e (n%24+24*l-i)
      rw [Nat.add_sub_of_le (by omega)] at h
      exact h.trans ih
  simpa only [Nat.mod_add_div] using step (n/24)

theorem runAt {k : ℕ} {a b : ZMod k} {i : ℕ}
    (e : runPair a b (i+24) = runPair a b i) {P Q : ℤ} (u : (P:ZMod k) = a)
    (v : (Q:ZMod k) = b) (n : ℕ) (low : i ≤ n%24) :
    (U P Q n:ZMod k) = (runPair a b (n%24)).1 := by
  rw [← reduce24 e n low, ← u, ← v, runPair_eq]

lemma oddStep {k : ℕ} (P Q : ℤ) (j : ℕ) :
    (U P Q (j+4):ZMod k) =
      ((P:ZMod k)^2-2*Q) * (U P Q (j+2):ZMod k) - (Q:ZMod k)^2*(U P Q j:ZMod k) := by
  have e : U P Q (j+4) = (P^2-2*Q)*U P Q (j+2) - Q^2*U P Q j := by
    rw [recU (j+2),recU (j+1),recU j]
    ring
  rw [e]
  push_cast
  rfl

theorem oddEq {k : ℕ} {P Q A B : ℤ} (x : (P:ZMod k)^2 = (A:ZMod k)^2)
    (y : (Q:ZMod k) = B) (n : ℕ) (hn : n%2=1) :
    (U P Q n:ZMod k) = (U A B n:ZMod k) := by
  match n with
  | 0 | 2 => omega
  | 1 => simp [U]
  | 3 =>
    simp only [U,Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_zero,y]
    linear_combination x
  | j+4 =>
    rw [oddStep,oddStep A B,x,y,oddEq x y (j+2) (by omega),oddEq x y j (by omega)]
end Granville
