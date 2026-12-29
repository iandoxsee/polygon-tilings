import Init

/-!
# Persistence of a binary difference on odd orbits

In the Lucas application a bit is a quadratic character, and each index prime
acts by a shift on residue classes. A shift whose iterates contain the common
odd-order step preserves non-invariance under that step. No group structure
or finiteness of the underlying type is needed.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with
the mathematics and formalization.
-/

namespace FirstPrimes.OddOrbit

universe u v
variable {X : Type u}

/-- The character bit of a quotient is the XOR of its two input bits. -/
def diff (f : X → Bool) (p : X → X) (x : X) : Bool :=
  f x ^^ f (p x)

def Invariant (h : X → X) (f : X → Bool) : Prop :=
  ∀ x, f (h x) = f x

/-- An odd period suffices. It need not be the least period. -/
def OddPeriod (h : X → X) : Prop :=
  ∃ k : Nat, ∀ x, Nat.repeat h (2*k+1) x = x

def ContainsStep (h p : X → X) : Prop :=
  ∃ n : Nat, h = Nat.repeat p (n+1)

variable {h p : X → X} {f : X → Bool}

private theorem commutes (hp : ContainsStep h p) (x : X) :
    h (p x) = p (h x) := by
  obtain ⟨n, rfl⟩ := hp
  suffices ∀ m, Nat.repeat p m (p x) = p (Nat.repeat p m x) from this (n+1)
  intro m
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg p ih

private theorem invariant_step (hp : ContainsStep h p) (hf : Invariant p f) :
    Invariant h f := by
  obtain ⟨n, rfl⟩ := hp
  intro x
  suffices ∀ m, f (Nat.repeat p m x) = f x from this (n+1)
  intro m
  induction m with
  | zero => rfl
  | succ m ih => exact (hf (Nat.repeat p m x)).trans ih

private theorem swap {a b c d : Bool} (e : (a ^^ b) = (c ^^ d)) :
    (b ^^ d) = (a ^^ c) := by
  revert e a b c d
  decide

/-- If the difference along h is constant on each h-orbit, f repeats after
two steps. The odd period then forces f to repeat after one step. -/
theorem odd_cancel (ho : OddPeriod h) (hg : Invariant h (diff f h)) :
    Invariant h f := by
  have two (x : X) : f (h (h x)) = f x := by
    have e := hg x
    unfold diff at e
    rw [Bool.xor_comm (f x)] at e
    exact Bool.xor_right_inj.mp e
  obtain ⟨k, hk⟩ := ho
  intro x
  have aux (m : Nat) : f (Nat.repeat h (2*m+1) x) = f (h x) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 2*(m+1)+1 = 2*m+1+2 by omega]
      exact (two (Nat.repeat h (2*m+1) x)).trans ih
  exact (aux k).symm.trans (congrArg f (hk x))

/-- A single allowed difference cannot destroy non-invariance. -/
theorem persists (ho : OddPeriod h) (hp : ContainsStep h p)
    (hf : ¬ Invariant h f) : ¬ Invariant h (diff f p) := by
  intro e
  apply hf
  apply odd_cancel ho
  apply invariant_step hp
  intro x
  have eq := e x
  unfold diff at eq
  rw [← commutes hp x] at eq
  exact swap eq.symm

/-- The list may have any length, including zero. -/
theorem fold_persists (ho : OddPeriod h) (hf : ¬ Invariant h f)
    (ps : List (X → X)) (hp : ∀ p ∈ ps, ContainsStep h p) :
    ¬ Invariant h (ps.foldl diff f) := by
  induction ps generalizing f with
  | nil => exact hf
  | cons p ps ih =>
    exact ih (persists ho (hp p List.mem_cons_self) hf)
      (fun q hq => hp q (List.mem_cons_of_mem p hq))

/-- At least one output is a nonsquare bit. -/
theorem exists_true (ho : OddPeriod h) (hf : ¬ Invariant h f)
    (ps : List (X → X)) (hp : ∀ p ∈ ps, ContainsStep h p) :
    ∃ x, (ps.foldl diff f) x = true := by
  apply Classical.byContradiction
  intro no
  apply fold_persists ho hf ps hp
  have zero (x : X) : (ps.foldl diff f) x = false := by
    cases e : (ps.foldl diff f) x with
    | false => rfl
    | true => exact False.elim (no ⟨x, e⟩)
  intro x
  exact (zero (h x)).trans (zero x).symm

private theorem rotate_fold (ps : List (X → X)) (t : X → X)
    (ht : ∀ p ∈ ps, ∀ y, t (p y) = p (t y)) (x : X) :
    ps.foldl diff (f ∘ t) x = ps.foldl diff f (t x) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    have step : diff (f ∘ t) p = diff f p ∘ t := by
      funext y
      simp only [diff, Function.comp_apply, ht p List.mem_cons_self y]
    rw [List.foldl_cons, List.foldl_cons, step]
    exact ih (fun q hq => ht q (List.mem_cons_of_mem p hq))

private theorem drop_bit (a b c : Bool) :
    ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by
  revert a b c
  decide

/-- Every row is a translate of the same character word up to a constant.
If the translates cover X at x, a nonempty list gives a true bit at x in
some row. The first difference cancels each row's constant. -/
theorem exists_row {I : Type v} (ho : OddPeriod h) (hf : ¬ Invariant h f)
    (ps : List (X → X)) (hp : ∀ p ∈ ps, ContainsStep h p) (hne : ps ≠ [])
    (x : X) (rot : I → X → X) (row : I → X → Bool)
    (hrot : ∀ i, ∀ p ∈ ps, ∀ y, rot i (p y) = p (rot i y))
    (hcover : ∀ y, ∃ i, rot i x = y)
    (hrow : ∀ i, ∃ c, ∀ y, row i y = (f (rot i y) ^^ c)) :
    ∃ i, ps.foldl diff (row i) x = true := by
  obtain ⟨y, hy⟩ := exists_true ho hf ps hp
  obtain ⟨i, hi⟩ := hcover y
  refine ⟨i, ?_⟩
  have eq : ps.foldl diff (row i) = ps.foldl diff (f ∘ rot i) := by
    obtain ⟨c, hc⟩ := hrow i
    cases ps with
    | nil => exact False.elim (hne rfl)
    | cons p rest =>
      have step : diff (row i) p = diff (f ∘ rot i) p := by
        funext z
        simp only [diff, hc, Function.comp_apply, drop_bit]
      rw [List.foldl_cons, List.foldl_cons, step]
  rw [eq, rotate_fold ps (rot i) (hrot i) x, hi, hy]

#check fold_persists
#check exists_row
#print axioms odd_cancel
#print axioms persists
#print axioms fold_persists
#print axioms exists_true
#print axioms exists_row

end FirstPrimes.OddOrbit
