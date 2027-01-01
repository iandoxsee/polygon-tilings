import Std
/-! Binary core of q3.md, §§3–4, with explicit geometric hypotheses. -/
namespace QuarterThree
variable {X S : Type}
theorem combine (a b c e l r : Bool)
    (h : (a ^^ b) = (l ^^ c ^^ r ^^ e)) :
    (a ^^ e) = ((b ^^ c) ^^ l ^^ r) := by
  revert h
  cases a <;> cases b <;> cases c <;> cases e <;> cases l <;> cases r <;> decide

def diff (f : X → Bool) (g : X → X) (x : X) := f x ^^ f (g x)

structure Slice (X S : Type) where
  f : X → Bool
  R : X → X
  dbl : X → X
  neg : X → X
  left : X → X
  right : X → X
  support : X → S
  D : S → Bool
  defect : ∀ x, diff f dbl x = D (support x)
  even : ∀ x, f (neg x) = f x
  identity : ∀ x, (f x ^^ f (left x)) =
    (D (support x) ^^ f (dbl (left x)) ^^ D (support (right x)) ^^ f (R x))
  cube : ∀ x, R (R (R x)) = x

namespace Slice
variable (s : Slice X S)
theorem rotate (x : X) : diff s.f s.R x =
    (s.D (s.support (s.left x)) ^^ s.D (s.support x) ^^ s.D (s.support (s.right x))) := by
  have e := s.defect (s.left x)
  unfold diff at *
  rw [← e]
  exact combine _ _ _ _ _ _ (s.identity x)

def Realizes (A B C : S) : Prop :=
  ∃ x, s.support x = A ∧ s.support (s.R x) = B ∧ s.support (s.R (s.R x)) = C ∧
    ∀ y, y = x ∨ y = s.R x ∨ y = s.R (s.R x) →
      s.support (s.left y) = s.support y ∧
      s.support (s.right y) = s.support (s.R y)

theorem cycle {A B C : S} (w : s.Realizes A B C) :
    (s.D A ^^ s.D B ^^ s.D C) = false := by
  obtain ⟨x, rfl, rfl, rfl, hw⟩ := w
  have step (y : X) (hy : y = x ∨ y = s.R x ∨ y = s.R (s.R x)) :
      (s.f y ^^ s.f (s.R y)) = s.D (s.support (s.R y)) := by
    change diff s.f s.R y = _
    rw [s.rotate, (hw y hy).1, (hw y hy).2, Bool.xor_self, Bool.false_xor]
  have h := step (s.R (s.R x)) (Or.inr (Or.inr rfl))
  rw [s.cube] at h
  rw [← h, ← step x (Or.inl rfl), ← step (s.R x) (Or.inr (Or.inl rfl))]
  generalize s.f x = a
  generalize s.f (s.R x) = b
  generalize s.f (s.R (s.R x)) = c
  cases a <;> cases b <;> cases c <;> decide

-- With 5 absent mark all sets. Otherwise mark the sets containing 5.
structure Patterns where
  empty : S
  mark : S → Bool
  one : ∀ A, mark A = true → s.Realizes A empty empty
  two : ∀ B, mark B = false → ∃ A, mark A = true ∧ s.Realizes A B empty

variable (p : s.Patterns)
theorem concentrated (A : S) :
    s.D A = if p.mark A then false else s.D p.empty := by
  have zero (B : S) (h : p.mark B = true) : s.D B = false := by
    have e := s.cycle (p.one B h)
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at e
    exact e
  cases h : p.mark A with
  | true => exact zero A h
  | false =>
    obtain ⟨B,hb,w⟩ := p.two A h
    have e := s.cycle w
    rw [zero B hb, Bool.false_xor] at e
    change s.D A = s.D p.empty
    apply Bool.xor_left_inj (z := s.D p.empty) |>.mp
    rw [e, Bool.xor_self]

-- The equivalence relation E identifies equal 5-slots (universal without 5).
inductive Word : (X → X) → Prop where
  | dbl : Word s.dbl
  | neg : Word s.neg
  | rot : Word s.R
  | mul {g h} : Word g → Word h → Word (fun x => h (g x))

structure Locality (E : X → X → Prop) : Prop where
  mark : ∀ x y, E x y → p.mark (s.support x) = p.mark (s.support y)
  dbl : ∀ x y, E x y → E (s.dbl x) (s.dbl y)
  neg : ∀ x y, E x y → E (s.neg x) (s.neg y)
  rot : ∀ x y, E x y → E (s.R x) (s.R y)
  left : ∀ x y, E x y → E (s.left x) (s.left y)
  right : ∀ x y, E x y → E (s.right x) (s.right y)

variable {E : X → X → Prop} (loc : s.Locality p E)
include loc
theorem sameD (x y : X) (e : E x y) : s.D (s.support x) = s.D (s.support y) := by
  rw [s.concentrated p, s.concentrated p (s.support y), loc.mark x y e]

theorem propagate {g} (w : s.Word g) (x y : X) (e : E x y) :
    E (g x) (g y) ∧ diff s.f g x = diff s.f g y := by
  induction w generalizing x y with
  | dbl =>
    refine ⟨loc.dbl x y e, ?_⟩
    rw [s.defect, s.defect, s.sameD p loc x y e]
  | neg =>
    refine ⟨loc.neg x y e, ?_⟩
    simp [diff, s.even]
  | rot =>
    refine ⟨loc.rot x y e, ?_⟩
    rw [s.rotate, s.rotate, s.sameD p loc x y e,
      s.sameD p loc _ _ (loc.left x y e), s.sameD p loc _ _ (loc.right x y e)]
  | @mul g h _ _ ig ih =>
    obtain ⟨eg,ag⟩ := ig x y e
    obtain ⟨eh,ah⟩ := ih _ _ eg
    have sum (t : X) : diff s.f (fun z => h (g z)) t =
        (diff s.f g t ^^ diff s.f h (g t)) := by
      simp [diff, ← Bool.xor_left_comm]
    exact ⟨eh, by rw [sum, sum y, ag, ah]⟩

def iter (g : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => iter g n (g x)

theorem oddReturn {g} (w : s.Word g) (x : X) (fixed : ∀ y, E y (g y))
    (k : Nat) (period : iter g (2*k+1) x = x) : s.f (g x) = s.f x := by
  have two (y : X) : s.f (g (g y)) = s.f y := by
    have h := (s.propagate p loc w y _ (fixed y)).2
    unfold diff at h
    rw [Bool.xor_comm (s.f (g y))] at h
    exact (Bool.xor_left_inj.mp h).symm
  have even (n : Nat) (y : X) : s.f (iter g (2*n) y) = s.f y := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ, iter, iter, ih, two]
  exact (even k (g x)).symm.trans (congrArg s.f period)

-- A chain of isolated odd-order motions in the largest prime.
inductive Connected (rel : X → X → Prop) : X → X → Prop where
  | refl (x) : Connected rel x x
  | step {x y} (g : X → X) (w : s.Word g) (fixed : ∀ t, rel t (g t))
      (k : Nat) (period : iter g (2*k+1) x = x) (tail : Connected rel (g x) y) :
      Connected rel x y

theorem independent {x y} (h : s.Connected E x y) : s.f x = s.f y := by
  induction h with
  | refl => rfl
  | step g w fixed k period _ ih =>
    exact (s.oddReturn p loc w _ fixed k period).symm.trans ih

end Slice
end QuarterThree
#print axioms QuarterThree.Slice.independent

namespace QuarterThree
-- A nontrivial point stabilizer has order either 2 or at least 3.
def Allowed (h n : Nat) : Prop := 2*n = h ∨ 3*n ≤ h
def incidences (h : Nat) : List Nat → Nat
  | [] => 0
  | n::ns => (h-n) + incidences h ns

theorem orbitCount (h z : Nat) (others : List Nat)
    (atLeastSeven : 7 ≤ z) (stab : 6*z ≤ h)
    (valid : ∀ n ∈ others, Allowed h n)
    (count : (h-z) + incidences h others + 2 = 2*h) : False := by
  cases others with
  | nil => simp [incidences] at count; omega
  | cons a l =>
    have ha := valid a (by simp)
    unfold Allowed at ha
    cases l with
    | nil => simp [incidences] at count; omega
    | cons b r =>
      have hb := valid b (by simp)
      unfold Allowed at hb
      cases r with
      | nil => simp [incidences] at count; omega
      | cons c t =>
        have hc := valid c (by simp)
        unfold Allowed at hc
        simp [incidences] at count
        omega
end QuarterThree
#print axioms QuarterThree.orbitCount

namespace QuarterThree.Slice
variable {X S : Type} (s : Slice X S) (p : s.Patterns)

inductive Slot where
  | zero | minus | plus | infinity

-- F at the auxiliary prime 3. The operations represent x+1, 2+2/x and 2/x.
def slices (inc shift inv : X → X) : Slot → X → Bool
  | .zero, x => s.f x
  | .minus, x => diff s.f s.dbl (inc x) ^^ s.f (shift x)
  | .plus, x => diff s.f s.dbl (inc (s.neg x)) ^^ s.f (shift (s.neg x))
  | .infinity, x => s.f (inv x)

-- E means equality in the 5-coordinate, P means agreement off the largest prime.
def Preserves (P : X → X → Prop) (g : X → X) : Prop :=
  ∀ x y, P x y → P (g x) (g y)

theorem exclusion {E P : X → X → Prop} (loc : s.Locality p E)
    (move : ∀ x y, P x y → s.Connected E x y)
    (inc shift inv : X → X)
    (hi : Preserves P inc) (hs : Preserves P shift) (hv : Preserves P inv)
    (hd : Preserves P s.dbl) (hn : Preserves P s.neg)
    (mixed : ∃ z x y, P x y ∧ s.slices inc shift inv z x ≠ s.slices inc shift inv z y) :
    False := by
  have f {x y} (h : P x y) : s.f x = s.f y := s.independent p loc (move x y h)
  have d {x y} (h : P x y) : diff s.f s.dbl x = diff s.f s.dbl y := by
    unfold diff
    rw [f h, f (hd _ _ h)]
  obtain ⟨z,x,y,h,ne⟩ := mixed
  apply ne
  cases z with
  | zero => exact f h
  | infinity => exact f (hv _ _ h)
  | minus =>
    simp only [slices, d (hi _ _ h), f (hs _ _ h)]
  | plus =>
    simp only [slices, d (hi _ _ (hn _ _ h)), f (hs _ _ (hn _ _ h))]
end QuarterThree.Slice
#print axioms QuarterThree.Slice.exclusion
