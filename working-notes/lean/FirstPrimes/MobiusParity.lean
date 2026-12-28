import FirstPrimes.SawMove
import FirstPrimes.Adjacent
import Mathlib.Tactic.LinearCombination

/-! The correction in §4, computed without division in a residue ring.
For level k, x runs over squarefree products of the listed primes, and
f x represents 2 U* at level k/x times a common odd denominator.
The inputs at the leaves record only their parities. -/
namespace FirstPrimes.MobiusParity
open FirstPrimes.Adjacent

def alt : List ℤ → (ℤ → ℤ) → ℤ → ℤ
  | [], f, x => f x
  | p :: ps, f, x => alt ps f x - alt ps f (p*x)

def weighted (f : ℤ → ℤ) (x : ℤ) := x * f x

/-- When p is selected, its affine increment is a p. -/
def Fits (f a : ℤ → ℤ) : List ℤ → ℤ → ℤ → Prop
  | [], x, b => ∃ t, f x = b + 2*t
  | p :: ps, x, b => Odd p ∧ Fits f a ps x b ∧ Fits f a ps (p*x) (b+a p)

def correction (a : ℤ → ℤ) : List ℤ → ℤ
  | [p,q] => (q-1)*a p + (p-1)*a q
  | _ => 0

theorem two {f a : ℤ → ℤ} {p q x b : ℤ} (h : Fits f a [p,q] x b) (hx : Odd x) :
    2 ∣ alt [p,q] f x ∧
    4 ∣ alt [p,q] (weighted f) x - alt [p,q] f x - correction a [p,q] := by
  simp only [Fits] at h
  obtain ⟨⟨u,hu⟩,⟨⟨v,hv⟩,⟨s,hs⟩,⟨t,ht⟩⟩,_,⟨m,hm⟩,⟨n,hn⟩⟩ := h
  obtain ⟨w,hw⟩ := hx
  simp only [alt,weighted,correction,hs,ht,hm,hn]
  constructor
  · exact ⟨s-t-m+n, by ring⟩
  · rw [hu,hv,hw]
    ring_nf
    omega

/-- At least two primes give integral half differences. At three or
more primes even the correction to their parities is zero. -/
theorem compare {f a : ℤ → ℤ} {ps : List ℤ} {x b : ℤ} (h : Fits f a ps x b)
    (hx : Odd x) (len : 2 ≤ ps.length) :
    2 ∣ alt ps f x ∧ 4 ∣ alt ps (weighted f) x - alt ps f x - correction a ps := by
  induction ps generalizing x b with
  | nil => simp at len
  | cons p ps ih =>
    match ps with
    | [] => simp at len
    | [q] => exact two h hx
    | q::r::rs =>
      obtain ⟨hp,h0,h1⟩ := h
      obtain ⟨u,v⟩ := ih h0 hx (by simp)
      obtain ⟨u',v'⟩ := ih h1 (hp.mul hx) (by simp)
      let s := q::r::rs
      change 2 ∣ alt s f x - alt s f (p*x) ∧ 4 ∣ alt s (weighted f) x -
        alt s (weighted f) (p*x) - (alt s f x - alt s f (p*x)) - 0
      unfold s
      exact ⟨dvd_sub u u',by omega⟩

/-- Extract the bit only after testing divisibility. -/
def bit (ps : List ℤ) (f : ℤ → ℤ) : Bit := ((alt ps f 1 / 2 : ℤ) : Bit)

theorem read {ps : List ℤ} {f g : ℤ → ℤ} (h : 4 ∣ alt ps f 1 - alt ps g 1) :
    bit ps f = bit ps g := by
  unfold bit
  rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

theorem cancel {ps : List ℤ} {f g a : ℤ → ℤ} {b c : ℤ}
    (hf : Fits f a ps 1 b) (hg : Fits g a ps 1 c) (len : 2 ≤ ps.length) :
    bit ps f + bit ps g = bit ps (weighted f) + bit ps (weighted g) := by
  have hf' := compare hf (by decide) len
  have hg' := compare hg (by decide) len
  suffices bit ps f - bit ps g = bit ps (weighted f) - bit ps (weighted g) by
    simpa only [show ∀ x y : Bit, x-y=x+y by decide] using this
  unfold bit
  rw [← Int.cast_sub,← Int.cast_sub,← sub_eq_zero,← Int.cast_sub,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

theorem integral {ps : List ℤ} {f a : ℤ → ℤ} {b : ℤ}
    (hf : Fits f a ps 1 b) (len : 2 ≤ ps.length) :
    2 ∣ alt ps (weighted f) 1 := by
  have ht := compare hf (by decide) len
  have he : 2 ∣ correction a ps := by
    match ps with
    | [p,q] =>
      obtain ⟨⟨u,hu⟩,⟨⟨v,hv⟩,_⟩,_⟩ := hf
      rw [correction]
      exact ⟨v*a p+u*a q,by rw [hu,hv];ring⟩
    | [] | [_] | _::_::_::_ => exact dvd_zero _
  omega

theorem opposite {ps : List ℤ} {f g a : ℤ → ℤ} {b c : ℤ}
    (hf : Fits f a ps 1 b) (hg : Fits g a ps 1 c) (len : 2 ≤ ps.length)
    (h : alt ps (weighted f) 1 = -alt ps (weighted g) 1) :
    bit ps f = bit ps g := by
  have hf' := compare hf (by decide) len
  have hg' := compare hg (by decide) len
  have he := integral hf len
  apply read
  omega

/-- The signed CRT calculation plus the two weighted sum identifications
yields (4). There is no common constant-term hypothesis for the parities. -/
theorem move_bit {ps : List ℤ} {f g a : ℤ → ℤ} {b e : ℤ}
    (hf : Fits f a ps 1 b) (hg : Fits g a ps 1 e) (len : 2 ≤ ps.length)
    (p L : ℕ) [Fact p.Prime] [NeZero L] (u : (ZMod L)ˣ)
    (hu : (u : ZMod L) = p) (c d t : ℤ) (hc : (c : ZMod p) ≠ 0)
    (hd : (d : ZMod p) ≠ 0) (ht : (p : ZMod L)*t = c) (odd : (2 : ZMod p) ≠ 0)
    (left : (alt ps (weighted f) 1 : ℚ) = 2*p*L*SawMove.B p L c (p*d))
    (right : (alt ps (weighted g) 1 : ℚ) = 2*p*L*SawMove.B p L (p*t) d) :
    bit ps f = bit ps g := by
  apply opposite hf hg len
  rw [SawMove.move_half p L u hu c d t hc hd ht odd, mul_neg, ← right] at left
  exact_mod_cast left

/-- Only the products selected by the list of primes are visited. -/
def OnCube (R : ℤ → Prop) : List ℤ → ℤ → Prop
  | [], x => R x
  | p::ps, x => OnCube R ps x ∧ OnCube R ps (p*x)

theorem linear {ps : List ℤ} {f g : ℤ → ℤ} {x y d m : ℤ}
    (h : OnCube (fun z => f (d*z) = m*g z) ps x) (hy : y = d*x) :
    alt ps f y = m * alt ps g x := by
  induction ps generalizing x y with
  | nil => rw [hy]; exact h
  | cons p ps ih =>
    obtain ⟨h0,h1⟩ := h
    change alt ps f y - alt ps f (p*y) = m*(alt ps g x - alt ps g (p*x))
    rw [ih h0 hy,ih h1 (show p*y = d*(p*x) by rw [hy]; ring),mul_sub]

/-- The adjoined case of (6), using 2k as the common multiplier
of U* at level k. Moving from n to 3n gives factors 9 and 3. -/
theorem adjoin {ps : List ℤ} {f g a h : ℤ → ℤ} {b c : ℤ}
    (hf : Fits f a ps 1 b) (hg : Fits g a ps 1 c) (len : 2 ≤ ps.length)
    (full : OnCube (fun z => h (1*z) = 9*f z) ps 1)
    (lower : OnCube (fun z => h (3*z) = 3*g z) ps 1) :
    bit (3::ps) h = bit ps (weighted f) + bit ps (weighted g) := by
  rw [← cancel hf hg len]
  have hu := (compare hf (by decide) len).1
  have hv := (compare hg (by decide) len).1
  unfold bit
  rw [alt,linear full (show (1:ℤ) = 1*1 by decide),linear lower rfl,
      ← Int.cast_add,← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

/-- For 9 dividing the upper level, both lists of primes are identical. -/
theorem paired {ps : List ℤ} {f g a h : ℤ → ℤ} {b c : ℤ}
    (hf : Fits f a ps 1 b) (hg : Fits g a ps 1 c) (len : 2 ≤ ps.length)
    (full : OnCube (fun z => g (1*z) = 9*h z) ps 1) :
    bit ps f + bit ps h = bit ps (weighted f) + bit ps (weighted g) := by
  rw [← cancel hf hg len]
  have hh := linear full (show (1:ℤ) = 1*1 by decide)
  rw [read (f := h) (g := g) (ps := ps) (by omega)]

end FirstPrimes.MobiusParity
