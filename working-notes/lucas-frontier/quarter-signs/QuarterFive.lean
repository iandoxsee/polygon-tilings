import Std
/-! The support correction and symmetry in q5.md §5.
The projective identities, the arithmetic hypotheses and the group action
are inputs. The five cases classify an entry at the largest prime p ≥ 19. -/
namespace QuarterFive

inductive Entry where
  | zero | pole | special | two | regular
  deriving DecidableEq, Repr
open Entry

-- special means -1/2. Negative inversion interchanges special and two.
def negInv : Entry → Entry
  | zero => pole
  | pole => zero
  | special => two
  | two => special
  | regular => regular

def evalAt (b : Entry) (e e' d d' : Bool) : Bool :=
  (match b with | pole | special => e' | _ => e) ^^
  (match b with | zero | special => d' | _ => d)

theorem compareSpecial (e e' d d' a a' b b' : Bool)
    (h : ∀ i, evalAt i e e' d d' = evalAt (negInv i) a a' b b') :
    (e ^^ e') = (d ^^ d') := by
  have hs := h special
  have hr := h regular
  change (e' ^^ d') = (a ^^ b) at hs
  change (e ^^ d) = (a ^^ b) at hr
  have w := hr.trans hs.symm
  clear h hs hr
  revert w
  cases e <;> cases d <;> cases e' <;> cases d' <;> decide

-- A choice of the remaining prime coordinates realizes each (I,empty)
-- and (empty,Z). Primes outside the two sets can all be assigned 2.
theorem sameChange {S : Type} (empty : S) (E Ep D Dp : S → Bool)
    (realize : ∀ i z, i = empty ∨ z = empty →
       ∃ a a' b b', ∀ t, evalAt t (E i) (Ep i) (D z) (Dp z) =
                             evalAt (negInv t) a a' b b') :
    ∃ c, (∀ i, (E i ^^ Ep i) = c) ∧ (∀ z, (D z ^^ Dp z) = c) := by
  have eq (i z : S) (h : i = empty ∨ z = empty) :
      (E i ^^ Ep i) = (D z ^^ Dp z) := by
    obtain ⟨a,a',b,b',he⟩ := realize i z h
    exact compareSpecial _ _ _ _ a a' b b' he
  refine ⟨E empty ^^ Ep empty, ?_, fun z => (eq empty z (Or.inl rfl)).symm⟩
  intro i
  exact (eq i empty (Or.inr rfl)).trans (eq empty empty (Or.inr rfl)).symm

-- The indicators for d_0(1-2/x), d_0(1+2x), w=0, R(w)=0, respectively.
def l (t : Entry) : Bool := decide (t = zero ∨ t = two)
def r (t : Entry) : Bool := decide (t = pole ∨ t = special)
def root (t : Entry) : Bool := decide (t = two)
def nextRoot (t : Entry) : Bool := decide (t = special)

theorem correction (t : Entry) (e d c a b : Bool) :
    (evalAt t e (e ^^ c) d (d ^^ c) ^^
      (a ^^ (c && l t)) ^^ (b ^^ (c && r t)) ^^
      (c && root t) ^^ (c && nextRoot t)) = (e ^^ d ^^ a ^^ b) := by
  cases t <;> cases e <;> cases d <;> cases c <;> cases a <;> cases b <;> decide

theorem symmetry (t : Entry) (e d c a b f f' : Bool)
    (slice : evalAt t e (e ^^ c) d (d ^^ c) =
       (f ^^ f' ^^ (a ^^ (c && l t)) ^^ (b ^^ (c && r t)))) :
    ((f ^^ (c && root t)) ^^ (f' ^^ (c && nextRoot t))) = (e ^^ d ^^ a ^^ b) := by
  rw [← correction t e d c a b, slice]
  simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, Bool.xor_self,
             Bool.xor_false]
  rw [← Bool.xor_assoc a a, Bool.xor_self, Bool.false_xor,
      ← Bool.xor_assoc b b, Bool.xor_self, Bool.false_xor]

-- After transitivity, g=f+c[entry=0] ignores p. Doubling preserves zero.
theorem removeCorrection (c g h d : Bool)
    (ordinary : (g ^^ h) = d)
    (axis : ((g ^^ c) ^^ (h ^^ c)) = (d ^^ c)) : c = false := by
  revert ordinary axis
  cases c <;> cases g <;> cases h <;> cases d <;> decide

#print axioms sameChange
#print axioms symmetry
#print axioms removeCorrection
end QuarterFive
