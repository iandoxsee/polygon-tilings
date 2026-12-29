import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! A simultaneous parity obstruction on exponent boxes. The signs have
been written as bits. No assumptions on the values between opposite
points are needed. This file verifies the finite-difference step only. -/
namespace FirstPrimes.RotationCube

abbrev Bit := ZMod 2
abbrev Signal := ℕ → Bit

def diff (w : ℕ) (f : Signal) : Signal := fun x => f x + f (x + w)

def deriv : ℕ → Signal → Signal
  | 0, f => f
  | n+1, f => diff 1 (deriv n f)

theorem twice (x : Bit) : x + x = 0 := by
  have h : (2 : Bit) = 0 := by decide
  rw [← two_mul, h, zero_mul]

lemma telescope (a b c : Bit) : (a+b)+(b+c) = a+c := by
  rw [add_assoc a, ← add_assoc b, twice, zero_add]

lemma commute (n w : ℕ) (f : Signal) :
    deriv n (diff w f) = diff w (deriv n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [deriv, deriv, ih]
    funext x
    simp only [diff, add_assoc, add_comm 1 w]
    ring

lemma deriv_add (m n : ℕ) (f : Signal) :
    deriv (m+n) f = deriv n (deriv m f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, deriv, ih, deriv]

theorem dyadic (k : ℕ) (f : Signal) :
    deriv (2^k) f = diff (2^k) f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, deriv_add, ih, ih]
    funext x
    simp only [diff, ← add_assoc]
    rw [add_assoc (f x + _), telescope]

lemma multiple (n w c : ℕ) (f : Signal) (b : Bit)
    (h : ∀ x, deriv (n+w) f x = b) (hw : ∃ k : ℕ, w = 2^k) :
    ∀ x, deriv n (diff (w*c) f) x = (c : Bit) * b := by
  obtain ⟨k,rfl⟩ := hw
  rw [commute]
  simp only [deriv_add, dyadic, diff] at h
  intro x
  induction c with
  | zero => simp [diff, twice]
  | succ c ih =>
    have t := h (x + 2^k*c)
    unfold diff at *
    rw [Nat.mul_succ, ← add_assoc, Nat.cast_succ, add_mul, one_mul, ← ih, ← t]
    exact (telescope _ _ _).symm

abbrev Steps := List (ℕ × ℕ)
def weight (l : Steps) := (l.map Prod.fst).sum
def corners : Steps → Signal → Bit
  | [], f => f 0
  | (w,c)::l, f => corners l (diff (w*c) f)

theorem corner_sum (l : Steps) (f : Signal) (b : Bit)
    (hw : ∀ p ∈ l, ∃ k : ℕ, p.1 = 2^k)
    (h : ∀ x, deriv (weight l) f x = b) :
    corners l f = (l.map (fun p => (p.2 : Bit))).prod * b := by
  induction l generalizing f b with
  | nil => simpa [corners, weight, deriv] using h 0
  | cons p l ih =>
    obtain ⟨w,c⟩ := p
    have hd := hw (w,c) (by simp)
    have ht : ∀ p ∈ l, ∃ k : ℕ, p.1 = 2^k := fun p hp => hw p (by simp [hp])
    have hh : ∀ x, deriv (weight l+w) f x = b := by
      simpa [weight, add_comm] using h
    rw [corners, ih _ _ ht (multiple _ _ _ _ _ hh hd)]
    simp only [List.map_cons, List.prod_cons]
    ring

/-- Each coordinate chooses one of two consecutive exponents. -/
def choices : Steps → List Steps
  | [] => [[]]
  | (w,c)::l => (choices l).map ((w,c) :: ·) ++
                  (choices l).map ((w,c+1) :: ·)

lemma weights_fixed (l u : Steps) (hu : u ∈ choices l) :
    u.map Prod.fst = l.map Prod.fst := by
  induction l generalizing u with
  | nil => simp [choices] at hu; simp [hu]
  | cons p l ih =>
    obtain ⟨w,c⟩ := p
    simp only [choices, List.mem_append, List.mem_map] at hu
    rcases hu with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ <;> simp [ih v hv]

def parity (u : Steps) : Bit := (u.map (fun p => (p.2 : Bit))).prod

lemma parity_sum (l : Steps) : ((choices l).map parity).sum = 1 := by
  induction l with
  | nil => simp [choices, parity]
  | cons p l ih =>
    obtain ⟨w,c⟩ := p
    simp only [choices, List.map_append, List.sum_append, List.map_map]
    have h (a : ℕ) :
        ((choices l).map (parity ∘ ((w,a) :: ·))).sum =
        (a : Bit) * ((choices l).map parity).sum := by
      generalize choices l = vs
      induction vs with
      | nil => simp
      | cons t ts ht =>
        simp only [List.map_cons, List.sum_cons, ht, mul_add]
        rfl
    rw [h, h, ih, mul_one, mul_one, Nat.cast_succ, ← add_assoc, twice, zero_add]

/-- Total parity over all exponent choices and all rotations is one.
The signal at each exponent corner may be chosen independently. -/
theorem rotation_cube (l : Steps) (k : ℕ) (f : Steps → Signal)
    (hw : ∀ w ∈ l.map Prod.fst, ∃ i : ℕ, w = 2^i)
    (hs : weight l = 2^k)
    (anti : ∀ u ∈ choices l, ∀ x, f u x + f u (x+2^k) = 1) :
    ((choices l).map fun u => corners u (f u)).sum = 1 := by
  have h : (choices l).map (fun u => corners u (f u)) = (choices l).map parity := by
    apply List.map_congr_left
    intro u hu
    have eq := weights_fixed l u hu
    have hh : ∀ p ∈ u, ∃ i : ℕ, p.1 = 2^i := by
      intro p hp
      apply hw
      rw [← eq]
      exact List.mem_map.mpr ⟨p,hp,rfl⟩
    have ht : weight u = 2^k := by unfold weight; rw [eq]; exact hs
    rw [corner_sum _ _ 1 hh, mul_one]
    · rfl
    · rw [ht, dyadic]
      exact anti u hu
  rw [h, parity_sum]

#print axioms dyadic
#print axioms corner_sum
#print axioms rotation_cube
end FirstPrimes.RotationCube
