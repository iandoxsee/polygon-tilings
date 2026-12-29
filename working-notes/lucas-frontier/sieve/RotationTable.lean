import RotationCube
import Mathlib.Algebra.Group.Basic

/-! Pass from the one-dimensional difference lemma to the actual rotations
of a table on a commutative group, including the quantitative exclusion. -/
namespace FirstPrimes.RotationCube

variable {G : Type*} [CommGroup G]

/-- Each row has a power-of-two weight, a lower exponent and a base. -/
abbrev Row (G : Type*) := ℕ × ℕ × G

def table (f : G → Bit) : List (Row G) → Bit
  | [] => f 1
  | (_,c,x)::l =>
      table (fun z => f (x^c*z)) l + table (fun z => f (x^(c+1)*z)) l

def rotations (t : G) : List (Row G) → List (List (Row G))
  | [] => [[]]
  | (w,c,x)::l =>
     (rotations t l).map ((w,c,x) :: ·) ++
     (rotations t l).map ((w,c,t^w*x) :: ·)

def total (t : G) (f : G → Bit) (l : List (Row G)) :=
  ((rotations t l).map (table f)).sum

lemma table_add (f g : G → Bit) (l : List (Row G)) :
    table (fun z => f z + g z) l = table f l + table g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨w,c,x⟩ := p
    simp only [table]
    rw [ih (fun z => f (x^c*z)) (fun z => g (x^c*z)),
        ih (fun z => f (x^(c+1)*z)) (fun z => g (x^(c+1)*z))]
    ring

def edge (f : G → Bit) (t x : G) (w c : ℕ) (z : G) :=
  f (x^c*z) + f ((t^w*x)^c*z)

lemma reduce_row (f : G → Bit) (t x : G) (w c : ℕ) (l : List (Row G)) :
    total t f ((w,c,x)::l) =
    total t (fun z => edge f t x w c z + edge f t x w (c+1) z) l := by
  unfold total
  simp only [rotations, List.map_append, List.sum_append, List.map_map]
  generalize rotations t l = ls
  induction ls with
  | nil => simp
  | cons u ls ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, table, edge, table_add]
    rw [add_add_add_comm, ih]
    simp only [edge]
    ring

def high (t : G) (f : G → Bit) (n : ℕ) (b : Bit) :=
  ∀ z : G, ∀ i, deriv n (fun j => f (t^j*z)) i = b

lemma edge_high (f : G → Bit) (t x : G) (w c n : ℕ) (hw : ∃ k : ℕ, w=2^k)
    (h : high t f (n+w) 1) : high t (edge f t x w c) n (c : Bit) := by
  intro z i
  have e : (fun j : ℕ => edge f t x w c (t^j*z)) =
      diff (w*c) (fun j => f (t^j*(x^c*z))) := by
    funext j
    unfold edge diff
    simp only [mul_pow, pow_add, pow_mul]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  rw [e, multiple _ _ _ _ _ (h (x^c*z)) hw, mul_one]

lemma deriv_plus (n : ℕ) (f g : Signal) :
    deriv n (fun j => f j + g j) = fun i => deriv n f i + deriv n g i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    simp only [deriv, ih, diff]
    ring

theorem high_total (t : G) (l : List (Row G)) (f : G → Bit)
    (hw : ∀ p ∈ l, ∃ k : ℕ, p.1 = 2^k)
    (h : high t f (l.map Prod.fst).sum 1) :
    total t f l = 1 := by
  induction l generalizing f with
  | nil => simpa [total, rotations, table, deriv] using h 1 0
  | cons p l ih =>
    obtain ⟨w,c,x⟩ := p
    rw [reduce_row]
    apply ih _ (fun p hp => hw p (by simp [hp]))
    have hs : high t f ((l.map Prod.fst).sum+w) 1 := by
      simpa only [List.map_cons, List.sum_cons, Nat.add_comm w] using h
    have hd := hw (w,c,x) (by simp)
    intro z i
    rw [deriv_plus (l.map Prod.fst).sum (fun j => edge f t x w c (t^j*z))
       (fun j => edge f t x w (c+1) (t^j*z))]
    dsimp only
    rw [edge_high f t x w c _ hd hs z i, edge_high f t x w (c+1) _ hd hs z i]
    rw [Nat.cast_succ, ← add_assoc, twice, zero_add]

theorem table_product (t : G) (k : ℕ) (l : List (Row G)) (f : G → Bit)
    (hw : ∀ p ∈ l, ∃ i : ℕ, p.1 = 2^i)
    (hs : (l.map Prod.fst).sum = 2^k)
    (anti : ∀ z, f z + f (t^(2^k : ℕ)*z) = 1) :
    total t f l = 1 := by
  apply high_total _ _ _ hw
  intro z i
  rw [hs, dyadic]
  unfold diff
  dsimp only
  rw [Nat.add_comm i, pow_add, mul_assoc]
  exact anti _

theorem rotation_count (t : G) (l : List (Row G)) :
    (rotations t l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨w,c,x⟩ := p
    simp only [rotations, List.length_append, List.length_map, ih,
      List.length_cons, pow_succ, Nat.mul_two]

/-- Each prescribed bit is contradicted somewhere in the rotation list. -/
theorem contrary_rotation (t : G) (k : ℕ) (l : List (Row G)) (f : G → Bit)
    (hw : ∀ p ∈ l, ∃ i : ℕ, p.1 = 2^i)
    (hs : (l.map Prod.fst).sum = 2^k)
    (anti : ∀ z, f z + f (t^(2^k : ℕ)*z) = 1) (b : Bit) :
    ∃ u ∈ rotations t l, table f u ≠ b := by
  have h := table_product t k l f hw hs anti
  unfold total at h
  by_contra! bad
  have e : (rotations t l).map (table f) = (rotations t l).map (fun _ => b) :=
    List.map_congr_left bad
  rw [e] at h
  cases l with
  | nil => exact (Nat.ne_of_gt (show 0 < (2:ℕ)^k from Nat.pow_pos (by decide))) hs.symm
  | cons p l =>
    obtain ⟨w,c,x⟩ := p
    simp only [rotations, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, twice] at h
    exact zero_ne_one h

#print axioms table_product
#print axioms rotation_count
#print axioms contrary_rotation
end FirstPrimes.RotationCube
