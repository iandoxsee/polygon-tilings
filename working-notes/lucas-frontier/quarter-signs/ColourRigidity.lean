import RecursiveNorm

namespace Granville.ColourRigidity
variable {B I C : Type*} [CommRing B] [CharP B 2]

/-- Two valid completions with a shared fourth vertex. -/
theorem compare (ac ae be bc de dc : B)
    (h : ac + be + ae + bc = 0) (k : ac + de + ae + dc = 0) :
    be + de = bc + dc := by
  have two : (2:B)=0 := CharP.cast_eq_zero B 2
  linear_combination h + k - (ac+ae+bc+dc)*two

/-- A vector label with fixed differences at common-colour neighbours
    is the sum of two vertex labels and a function of the edge colour.
    The extension assumptions include repeated old vertices. -/
theorem split (m : I → I → B) (D : I → I → C) (o : I)
    (sym : ∀ a b, m a b = m b a) (ds : ∀ a b, D a b = D b a)
    (triple : ∀ a b c, ∃ e, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ D a e = D c e ∧ D b e = D c e)
    (pair : ∀ a b col, ∃ e, e ≠ a ∧ e ≠ b ∧ D a e = col ∧ D b e = col)
    (diff : ∀ a b e f, e ≠ a → e ≠ b → f ≠ a → f ≠ b →
      D a e = D b e → D a f = D b f → m a e + m b e = m a f + m b f) :
    ∃ (u : I → B) (k : C → B), ∀ a b, a ≠ b →
      m a b = u a + u b + k (D a b) := by
  classical
  have two : (2:B)=0 := CharP.cast_eq_zero B 2
  choose t ht using fun a => triple a a o
  let u := fun a => m a (t a) + m o (t a)
  have base : ∀ a e, e ≠ a → e ≠ o → D a e = D o e → u a = m a e + m o e := by
    intro a e ha ho h
    obtain ⟨x,_,y,z,_⟩ := ht a
    exact diff a o _ _ x y ha ho z h
  have rel : ∀ a b e, e ≠ a → e ≠ b → D a e = D b e →
      u a + u b = m a e + m b e := by
    intro a b e ha hb h
    obtain ⟨c,x,y,z,i,j⟩ := triple a b o
    rw [base a c x z i,base b c y z j,diff a b e c ha hb x y h (i.trans j.symm)]
    linear_combination m o c * two
  let v := fun a b => m a b + u a + u b
  have same : ∀ a b e, e ≠ a → e ≠ b → D a e = D b e → v a e = v b e := by
    intro a b e x y h
    dsimp [v]
    linear_combination rel a b e x y h + (m a e-u b)*two
  have vs : ∀ a b, v a b = v b a := by
    intro a b
    dsimp [v]
    rw [sym a b]
    ring
  choose t' ht' using fun col => pair o o col
  refine ⟨u,fun col => v o (t' col),?_⟩
  intro a b ab
  obtain ⟨e,x,y,i,j⟩ := pair a o (D a b)
  obtain ⟨z,_,l,_⟩ := ht' (D a b)
  have q : v a b = v o (t' (D a b)) := by
    calc
      v a b = v b a := vs _ _
      _ = v e a := same b e a ab x.symm (by rw [ds b a,ds e a,i])
      _ = v a e := vs _ _
      _ = v o e := same a o e x y (i.trans j.symm)
      _ = v e o := vs _ _
      _ = v (t' (D a b)) o := same e _ o y.symm z.symm (by rw [ds e o,ds _ o,j,l])
      _ = _ := vs _ _
  change m a b = u a + u b + v o (t' (D a b))
  rw [← q]
  dsimp [v]
  linear_combination -(u a + u b)*two

/-- A matched pair of cross colours makes the two right sides
    identical, leaving arbitrary colours on the remaining pair. -/
theorem matched (a b c e x y s t : B) :
    (a+c+x)+(b+e+y)+((a+e+s)+(b+c+t)) = x+y+s+t ∧
    (a+c+x)+(b+e+y)+((a+b+s)+(c+e+t)) = x+y+s+t := by
  have two : (2:B)=0 := CharP.cast_eq_zero B 2
  constructor <;> linear_combination (a+b+c+e)*two

#print axioms compare
#print axioms split
#print axioms matched
end Granville.ColourRigidity
