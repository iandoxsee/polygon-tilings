import Std

/- Binary computation for the finite centers in conjugate-route.md.
A natural number encodes coefficients in ascending degree by its bits.
The global descent, reduction to Newton sums and interpretation as
Artin–Schreier trace conditions are mathematical inputs. -/
namespace ConjugateRoute

/-- Consecutive F_d(X+c), reduced modulo (2,X^10). -/
def state (c : Bool) : Nat → Nat × Nat
  | 0 => (1, if c then 2 else 3)
  | n+1 =>
    let (a,b) := state c n
    (b, (a ^^^ (2*b) ^^^ (if c then b else 0)) % 1024)

set_option maxRecDepth 8000 in
theorem period (c : Bool) (n : Nat) : state c (96+n) = state c n := by
  induction n with
  | zero => cases c <;> decide
  | succ n ih =>
    rw [← Nat.add_assoc, state, ih, state]

/-- Newton sums at exponents 3,5,9. A sum at an even exponent repeats
    the value at the halved exponent over the binary field. -/
def triples (w : Nat) : Bool × Bool × Bool :=
  let a := w.testBit
  let b := a 1
  let u := a 3 ^^ (a 1 && b) ^^ (a 2 && b)
  let v := a 5 ^^ (a 1 && b) ^^ (a 2 && u) ^^ (a 3 && b) ^^ (a 4 && b)
  let x := a 7 ^^ (a 1 && u) ^^ (a 2 && v) ^^ (a 3 && b) ^^ (a 4 && u) ^^ (a 5 && b) ^^ (a 6 && b)
  let y := a 9 ^^ (a 1 && b) ^^ (a 2 && x) ^^ (a 3 && u) ^^ (a 4 && v) ^^ (a 5 && b) ^^ (a 6 && u)
    ^^ (a 7 && b) ^^ (a 8 && b)
  (u,v,y)


def test (c : Bool) (d : Nat) : Prop :=
  let w := (state c d).1
  let (a,b,e) := triples w
  w % 2 = 1 ∧ (a ≠ b ∨ a ≠ e ∨ w.testBit 1 = a)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem traceDichotomy (c : Bool) (d : Nat) (odd : d % 2 = 1) (third : d % 3 ≠ 1)
    (twist : c = true → d % 24 ≠ 15) : test c d := by
  by_cases small : d < 96
  · have : d=3 ∨ d=5 ∨ d=9 ∨ d=11 ∨ d=15 ∨ d=17 ∨ d=21 ∨ d=23 ∨ d=27 ∨ d=29 ∨ d=33 ∨ d=35 ∨ d=39 ∨ d=41 ∨ d=45 ∨ d=47 ∨ d=51 ∨ d=53 ∨ d=57 ∨ d=59 ∨ d=63 ∨ d=65 ∨ d=69 ∨ d=71 ∨ d=75 ∨ d=77 ∨ d=81 ∨ d=83 ∨ d=87 ∨ d=89 ∨ d=93 ∨ d=95 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases c <;>
      first | (unfold test; dsimp only; decide) | (exact False.elim (twist rfl rfl))
  · obtain ⟨n,rfl⟩ : ∃ n, d=96+n := ⟨d-96, by omega⟩
    unfold test
    rw [period]
    exact traceDichotomy c n (by omega) (by omega) (fun h => by specialize twist h; omega)
termination_by d

/-- The quartet (0,1,k,(d+1)/2), in Frobenius exponents, gives a
    trace of one for at least one k. -/
theorem finiteCenter (c : Bool) (d : Nat) (size : d ≥ 7)
    (odd : d % 2 = 1) (third : d % 3 ≠ 1)
    (twist : c = true → d % 24 ≠ 15) (h : Nat → Bool)
    (moments : triples (state c d).1 = (h 1,h 2,h 3))
    (diagonal : (state c d).1.testBit 1 = h 0)
    (rank : ∃ i, 1 ≤ i ∧ i ≤ d/2 ∧ h i ≠ h 0) :
    ∃ k, 2 ≤ k ∧ k ≤ d/2 ∧ h k ≠ h (k-1) := by
  apply Classical.byContradiction
  intro bad
  have flat (k : Nat) (lo : 1 ≤ k) (hi : k ≤ d/2) : h k = h 1 := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk : k=0
      · subst k; rfl
      · have hprev := ih (by omega) (by omega)
        exact (Classical.byContradiction fun hn => bad ⟨k+1, by omega, hi, hn⟩ : h (k+1)=h k).trans hprev
  have eq := traceDichotomy c d odd third twist
  unfold test at eq
  dsimp only at eq
  rw [moments] at eq
  dsimp only at eq
  rcases eq.2 with e|e|e
  · exact e (flat 2 (by omega) (by omega)).symm
  · exact e (flat 3 (by omega) (by omega)).symm
  · obtain ⟨i,hlo,hhi,ne⟩ := rank
    exact ne ((flat i hlo hhi).trans (e.symm.trans diagonal))

#print axioms finiteCenter
end ConjugateRoute
