import Std

/-! The exact support test on the full group, including the extra sign. -/
namespace MixedSupport
variable {S : Type}

def delta (s : S → S) (f : S → Bool) : S → Bool := fun x => f x ^^ f (s x)
def run : List (S → S) → (S → Bool) → (S → Bool)
  | [], f => f
  | s::ss, f => run ss (delta s f)
def inv (t : S → S) (f : S → Bool) := ∀ x, f (t x) = f x

def iter (s : S → S) : Nat → S → S
  | 0, x => x
  | n+1, x => s (iter s n x)

theorem passes {s t : S → S} (comm : ∀ x, s (t x) = t (s x))
    (power : ∃ n, ∀ x, iter s n x = t x)
    (cube : ∀ x, t (t (t x)) = x) (f : S → Bool) :
    inv t (delta s f) ↔ inv t f := by
  constructor
  · intro h
    have ha : inv s (delta t f) := by
      intro x
      specialize h x
      simp only [delta, comm] at h ⊢
      cases a : f x <;> cases b : f (t x) <;> cases c : f (s x) <;>
        cases d : f (t (s x)) <;> simp_all
    have hb : inv t (delta t f) := by
      intro x
      obtain ⟨n,hn⟩ := power
      rw [←hn]
      clear hn
      induction n with
      | zero => rfl
      | succ k ih => rw [iter,ha,ih]
    intro x
    have l := hb x
    have m := hb (t x)
    simp only [delta,cube] at l m
    cases a : f x <;> cases b : f (t x) <;> cases c : f (t (t x)) <;> simp_all
  · intro h x
    simp only [delta,comm,h x,h (s x)]

theorem preserves {t : S → S} (cube : ∀ x, t (t (t x)) = x)
    (ss : List (S → S))
    (good : ∀ s ∈ ss, (∀ x, s (t x) = t (s x)) ∧ ∃ n, ∀ x, iter s n x = t x)
    (f : S → Bool) : inv t (run ss f) ↔ inv t f := by
  induction ss generalizing f with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨c,h⟩ := good s (by simp)
    rw [run,ih (fun z hz => good z (List.mem_cons_of_mem _ hz)),passes c h cube]

theorem supported (A : S → Prop) (ss : List (S → S))
    (bad : ∀ s ∈ ss, ∀ x, ¬A x → ¬A (s x)) (f : S → Bool)
    (hf : ∀ x, ¬A x → f x = false) :
    ∀ x, ¬A x → run ss f x = false := by
  induction ss generalizing f with
  | nil => exact hf
  | cons s ss ih =>
    apply ih (fun z hz => bad z (List.mem_cons_of_mem _ hz)) (delta s f)
    intro x h
    rw [delta,hf x h,hf _ (bad s (by simp) _ h)]
    rfl

/-- A pair in the same order-three orbit detects the full vector iff the
exceptional product alone is nonzero. The fiber can be any translate. -/
theorem exact_support {t : S → S} (cube : ∀ x, t (t (t x)) = x)
    (A : S → Prop) (away : ∀ x, A x → ¬ A (t x))
    (bs gs : List (S → S))
    (bad : ∀ s ∈ bs, ∀ x, ¬A x → ¬A (s x))
    (good : ∀ s ∈ gs, (∀ x, s (t x) = t (s x)) ∧ ∃ n, ∀ x, iter s n x = t x)
    (f : S → Bool) (hf : ∀ x, ¬A x → f x = false) :
    (∃ x, run gs (run bs f) (t x) ≠ run gs (run bs f) x) ↔
    (∃ x, run bs f x = true) := by
  have e := preserves cube gs good (run bs f)
  have z := supported A bs bad f hf
  constructor
  · rintro ⟨x,hx⟩
    apply Classical.byContradiction
    intro no
    apply hx
    apply e.mpr
    have he (y : S) : run bs f y = false := by
      cases hy : run bs f y
      · rfl
      · exact False.elim (no ⟨y,hy⟩)
    exact fun y => (he _).trans (he y).symm
  · rintro ⟨x,hx⟩
    apply Classical.byContradiction
    intro no
    have hi : inv t (run gs (run bs f)) :=
      fun y => Classical.byContradiction fun h => no ⟨y,h⟩
    have ha : A x := Classical.byContradiction fun h => by
      have := z x h
      simp_all
    have ht := e.mp hi x
    rw [z _ (away x ha),hx] at ht
    contradiction

#print axioms exact_support
end MixedSupport
