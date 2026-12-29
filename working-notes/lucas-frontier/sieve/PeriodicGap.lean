import PeriodicSamples
/-! Discrete recovery of a folded cutoff. On y=1,...,b, a column
has an odd first length 2m+1 and even final length 2m or 2m+2.
The cutoff at q=2b+1 has remainder t or 2b-t, respectively. -/
namespace FirstPrimes.PeriodicFilter
structure Column where
  m : ℕ
  t : ℕ
  upper : Bool

namespace Column
def base (C : Column) : ℕ := if C.upper then C.m+1 else C.m
def cutoff (C : Column) (b : ℕ) : ℤ :=
  (↑C.m:ℤ)*(2*b+1) + if C.upper then 2*(b:ℤ)-C.t else C.t
def len (C : Column) (y : ℤ) : ℕ :=
  if y≤C.t then 2*C.m+1 else 2*C.base

variable {a b q : ℕ} {C D : Column}

/-- Compare any long constant cell against an interior reference. -/
lemma cell (ha : Squarefree a) (big : 2<a) (cp : a.Coprime q)
    {c : Bit} (le : ∀ y, 1 ≤ y → y ≤ (b:ℤ) → C.len y ≤ a)
    (mid : ∀ y, 1 ≤ y → y ≤ (b:ℤ) → 0 < D.len y ∧ D.len y < a)
    (matchs : ∀ y, 1 ≤ y → y ≤ (b:ℤ) →
      samples a q (C.len y) y = samples a q (D.len y) y + c)
    (u : ℕ) (h : u+a≤b) (L M : ℕ)
    (left : ∀ y : ℤ, ↑u < y → y ≤ (u:ℤ)+a → C.len y = L)
    (right : ∀ y : ℤ, ↑u < y → y ≤ (u:ℤ)+a → D.len y = M) :
    L=M := by
  have l := le ((u:ℤ)+1) (by omega) (by omega)
  have m := mid ((u:ℤ)+1) (by omega) (by omega)
  rw [left _ (by omega) (by omega)] at l
  rw [right _ (by omega) (by omega)] at m
  have con := (block_iff ha big cp l m.2.le ((u:ℤ)+1) c).mp (by
    intro z lo hi
    have e := matchs z (by omega) (by omega)
    rw [left _ (by omega) (by omega),right _ (by omega) (by omega)] at e
    exact e)
  omega

lemma close (big : 2<a) (wide : 3*a≤b) (tx : C.t≤b) (ty : D.t≤b)
    (l : C.t < D.t+a) (r : D.t < C.t+a)
    (first : a≤C.t → a≤D.t → C.m=D.m)
    (last : C.t+a≤b → D.t+a≤b → C.base=D.base) :
    |C.cutoff b-D.cutoff b| < 3*(a:ℤ) := by
  by_cases e : C.m=D.m
  · have hm : (C.m:ℤ)*(2*(b:ℤ)+1)=(D.m:ℤ)*(2*(b:ℤ)+1) := by rw [e]
    unfold cutoff
    rw [hm,add_sub_add_left_eq_sub,abs_lt]
    unfold base at last
    cases x : C.upper <;> cases y : D.upper <;> simp [x,y] at * <;> omega
  have two : C.t+a≤b ∧ D.t+a≤b := by omega
  have d := last two.1 two.2
  have baseq : (C.base:ℤ)*(2*(b:ℤ)+1)=(D.base:ℤ)*(2*(b:ℤ)+1) := by rw [d]
  have trans (X : Column) :
      X.cutoff b = (X.base:ℤ)*(2*(b:ℤ)+1) + if X.upper then -(X.t:ℤ)-1 else X.t := by
    unfold cutoff base
    cases X.upper <;> simp; ring
  rw [trans,trans,baseq,add_sub_add_left_eq_sub,abs_lt]
  split_ifs <;> omega

/-- The discrete version needs only 3a≤b and loses strictly less
than 3a positions whenever one column has only interior lengths. -/
theorem recover (ha : Squarefree a) (big : 2<a) (cp : a.Coprime q)
    (wide : 3*a≤b) (tx : C.t≤b) (ty : D.t≤b)
    {c : Bit} (le : ∀ y, 1 ≤ y → y ≤ (b:ℤ) → C.len y ≤ a)
    (mid : ∀ y, 1 ≤ y → y ≤ (b:ℤ) → 0 < D.len y ∧ D.len y < a)
    (matchs : ∀ y, 1 ≤ y → y ≤ (b:ℤ) →
      samples a q (C.len y) y = samples a q (D.len y) y + c) :
    |C.cutoff b-D.cutoff b| < 3*(a:ℤ) := by
  have h := cell ha big cp le mid matchs
  apply close big wide tx ty
  · by_contra! e
    have x := h D.t (by omega) (2*C.m+1) (2*D.base)
      (fun y l r => if_pos (by omega)) (fun y l r => if_neg (by omega))
    omega
  · by_contra! e
    have x := h C.t (by omega) (2*C.base) (2*D.m+1)
      (fun y l r => if_neg (by omega)) (fun y l r => if_pos (by omega))
    omega
  · intro x y
    have z := h 0 (by omega) (2*C.m+1) (2*D.m+1)
      (fun y l r => if_pos (by omega)) (fun y l r => if_pos (by omega))
    omega
  · intro x y
    have z := h (max C.t D.t) (by omega) (2*C.base) (2*D.base)
      (fun y l r => if_neg (by omega)) (fun y l r => if_neg (by omega))
    omega

/-- If the reference vanishes, one of the two ends must be close. -/
theorem endpoint (ha : Squarefree a) (big : 2<a) (cp : a.Coprime q)
    (wide : 2*a≤b) (tx : C.t≤b)
    {c : Bit} (le : ∀ y, 1 ≤ y → y ≤ (b:ℤ) → C.len y ≤ a)
    (matchs : ∀ y, 1 ≤ y → y ≤ (b:ℤ) → samples a q (C.len y) y = c) :
    |2*C.cutoff b+1| < 2*(a:ℤ) ∨
    |2*C.cutoff b+1-(a:ℤ)*(2*b+1)| < 2*(a:ℤ) := by
  have seg (u : ℕ) (h : u+a≤b) (L : ℕ)
      (constant : ∀ y : ℤ, ↑u < y → y ≤ (u:ℤ)+a → C.len y = L) : L=0 ∨ L=a := by
    have l := le ((u:ℤ)+1) (by omega) (by omega)
    rw [constant _ (by omega) (by omega)] at l
    have con := (block_iff ha big cp l (Nat.zero_le a) ((u:ℤ)+1) c).mp (by
      intro z lo hi
      have e := matchs z (by omega) (by omega)
      rw [constant _ (by omega) (by omega)] at e
      rw [e]
      simp [samples])
    omega
  have first (h : a≤C.t) : 2*C.m+1=a := by
    have k := seg 0 (by omega) (2*C.m+1) (fun y l r => if_pos (by omega))
    omega
  have last (h : C.t+a≤b) : 2*C.base=0 ∨ 2*C.base=a :=
    seg C.t h _ (fun y l r => if_neg (by omega))
  by_cases h : a≤C.t
  · have p := first h
    have t : b < C.t+a := by
      by_contra! bad
      have z := last bad
      unfold base at z
      split at z <;> omega
    right
    have form : 2*C.cutoff b+1-(a:ℤ)*(2*b+1) =
        if C.upper then 2*((b:ℤ)-C.t) else 2*((C.t:ℤ)-b) := by
      rw [← p]
      unfold cutoff
      cases C.upper <;> simp <;> ring
    rw [form,abs_lt]
    split <;> omega
  have form : 2*C.cutoff b+1 =
      (↑(2*C.base):ℤ)*(2*b+1) + if C.upper then -(2*(C.t:ℤ)+1) else 2*(C.t:ℤ)+1 := by
    unfold cutoff base
    cases C.upper <;> simp <;> ring
  rw [form]
  rcases last (by omega) with e|e
  · left
    rw [e,Nat.cast_zero,zero_mul,zero_add,abs_lt]
    split <;> omega
  · right
    rw [e,add_sub_cancel_left,abs_lt]
    split <;> omega

#print axioms recover
#print axioms endpoint
end Column
end FirstPrimes.PeriodicFilter
