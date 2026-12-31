import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Short differences on a modular line with a composite modulus.

For t+1 hits in the box, the shortest horizontal step is also short
vertically. Keep the actual step rather than reducing it to a primitive
direction, since cancellation may otherwise change the modulus.
Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.CompositeLine
open Finset

variable {B n x e i j k w u v : ℤ}

structure Hit (B n x e i w : ℤ) : Prop where
  lo : B < i
  hi : i ≤ 2*B
  vert : |w| ≤ 2*B
  modEq : w ≡ i*x-e [ZMOD n]

structure Step (B n x d r : ℤ) : Prop where
  horiz : |d| ≤ B
  vert : |r| ≤ 4*B
  modEq : r ≡ d*x [ZMOD n]

theorem diff (a : Hit B n x e i w) (b : Hit B n x e j u) :
    Step B n x (j-i) (u-w) := by
  constructor
  · exact abs_sub_le_iff.mpr ⟨by linarith [a.lo,b.hi],by linarith [b.lo,a.hi]⟩
  · exact (abs_sub u w).trans (by linarith [a.vert,b.vert])
  · simpa only [sub_mul,sub_sub_sub_cancel_right] using b.modEq.sub a.modEq

/-- Even differences from distinct translates of the same modular line
are parallel in this box. No primality or invertibility is needed. -/
theorem parallel {d r D R : ℤ} (hn : 8*B^2 < n)
    (a : Step B n x d r) (b : Step B n x D R) :
    d*R = D*r := by
  have h : D*r ≡ d*R [ZMOD n] := by
    have e : D*(d*x) = d*(D*x) := by ring
    exact (a.modEq.mul_left D).trans (e ▸ (b.modEq.mul_left d).symm)
  have h₁ : |d*R| ≤ B*(4*B) := by
    rw [abs_mul]
    exact mul_le_mul a.horiz b.vert (abs_nonneg _) ((abs_nonneg _).trans a.horiz)
  have h₂ : |D*r| ≤ B*(4*B) := by
    rw [abs_mul]
    exact mul_le_mul b.horiz a.vert (abs_nonneg _) ((abs_nonneg _).trans b.horiz)
  have lim : |d*R-D*r| < n := by
    exact (abs_sub _ _).trans_lt (by nlinarith)
  rw [abs_lt] at lim
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h.dvd (by omega))

/-- Any three hits are collinear over the integers, including in the
range n ≥ 100 B² originally used in the argument. -/
theorem collinear (hn : 8*B^2 < n) (a : Hit B n x e i w)
    (b : Hit B n x e j u) (c : Hit B n x e k v) :
    (j-i)*(v-w) = (k-i)*(u-w) :=
  parallel hn (diff a b) (diff a c)

theorem same_step {d r y : ℤ} (hn : 0 < n)
    (a : Step B n x d r) (b : Step B n y d r) :
    x ≡ y [ZMOD n / (n.gcd d : ℤ)] :=
  Int.ModEq.cancel_left_div_gcd hn (a.modEq.symm.trans b.modEq)

/-- Among t+1 hits in strictly increasing horizontal order there is
an actual difference (d,r) with t*d ≤ B and t*|r| ≤ 4B. -/
theorem short_step (hn : 8*B^2 < n) {t : ℕ} (ht : 0 < t)
    (I W : ℕ → ℤ) (hits : ∀ a ≤ t, Hit B n x e (I a) (W a))
    (inc : ∀ a < t, I a < I (a+1)) :
    ∃ a < t, let d := I (a+1)-I a
             let r := W (a+1)-W a
             0 < d ∧ (t:ℤ)*d ≤ B ∧ (t:ℤ)*|r| ≤ 4*B ∧ Step B n x d r := by
  obtain ⟨a,ha,minimal⟩ := (range t).exists_min_image (fun b => I (b+1)-I b)
    ⟨0,mem_range.mpr ht⟩
  have hat := mem_range.mp ha
  let d := I (a+1)-I a
  let r := W (a+1)-W a
  let D := I t-I 0
  let R := W t-W 0
  have hd : 0 < d := sub_pos.mpr (inc a hat)
  have hstep : Step B n x d r := diff (hits a hat.le) (hits (a+1) hat)
  have hfull : Step B n x D R := diff (hits 0 (Nat.zero_le t)) (hits t le_rfl)
  have hspan : (t:ℤ)*d ≤ D := by
    have h : (∑ _b ∈ range t, d) ≤ ∑ b ∈ range t, (I (b+1)-I b) := sum_le_sum minimal
    rw [sum_const,card_range,nsmul_eq_mul,sum_range_sub] at h
    exact h
  have hD : 0 < D := lt_of_lt_of_le (mul_pos (by exact_mod_cast ht) hd) hspan
  refine ⟨a,hat,hd,hspan.trans ((le_abs_self D).trans hfull.horiz),?_,hstep⟩
  have eq := congrArg (fun z : ℤ => |z|) (parallel hn hstep hfull)
  simp only [abs_mul,abs_of_pos hd,abs_of_pos hD] at eq
  apply le_of_mul_le_mul_left _ hD
  calc
    D * ((t:ℤ)*|r|) = (t:ℤ)*(D*|r|) := by ring
    _ = ((t:ℤ)*d)*|R| := by rw [← eq,mul_assoc]
    _ ≤ D*(4*B) := mul_le_mul hspan hfull.vert (abs_nonneg _) hD.le

/-- The explicit scale n ≥ 100 B² implies the determinant condition
as soon as a single hit exists. -/
theorem box_collinear (hn : 100*B^2 ≤ n) (a : Hit B n x e i w)
    (b : Hit B n x e j u) (c : Hit B n x e k v) :
    (j-i)*(v-w) = (k-i)*(u-w) := by
  have hB : 0 < B := by linarith [a.lo,a.hi]
  exact collinear (by nlinarith [mul_pos hB hB]) a b c

/-- Encode the possible x at fixed d by adding a digit smaller than
gcd(n,d) to r. Since r is divisible by this gcd, no information is lost.
This compensates for the failure of cancellation at composite n. -/
def code (n d x r : ℤ) : ℤ := r + x / (n / (n.gcd d : ℤ))

private theorem digit {d : ℤ} (hx : 0 ≤ x) (hxn : x < n) :
    0 ≤ x / (n / (n.gcd d : ℤ)) ∧ x / (n / (n.gcd d : ℤ)) < (n.gcd d : ℤ) := by
  have hd := Int.gcd_dvd_left n d
  have hp := Int.ediv_pos_of_pos_of_dvd (lt_of_le_of_lt hx hxn) (Int.natCast_nonneg _) hd
  refine ⟨Int.ediv_nonneg hx hp.le,(Int.ediv_lt_iff_lt_mul hp).mpr ?_⟩
  rw [mul_comm,Int.ediv_mul_cancel hd]
  exact hxn

private theorem decode {d r : ℤ} (hx : 0 ≤ x) (hxn : x < n)
    (a : Step B n x d r) :
    code n d x r % (n.gcd d : ℤ) = x / (n / (n.gcd d : ℤ)) := by
  have hh := a.modEq.of_dvd (Int.gcd_dvd_left n d)
  unfold Int.ModEq at hh
  have hz : r % (n.gcd d : ℤ) = 0 := hh.trans
    (Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Int.gcd_dvd_right n d) x))
  obtain ⟨lo,hi⟩ := digit (d := d) hx hxn
  unfold code
  rw [Int.add_emod,hz,zero_add,Int.emod_eq_of_lt lo hi,Int.emod_eq_of_lt lo hi]

theorem code_injective {d r R y : ℤ} (hx : 0 ≤ x) (hxn : x < n)
    (hy : 0 ≤ y) (hyn : y < n) (a : Step B n x d r) (b : Step B n y d R)
    (eq : code n d x r = code n d y R) : x = y ∧ r = R := by
  have hd := decode hx hxn a
  rw [eq,decode hy hyn b] at hd
  unfold code at eq
  rw [hd] at eq
  have he : r = R := add_right_cancel eq
  subst R
  have hm := same_step (lt_of_le_of_lt hx hxn) a b
  unfold Int.ModEq at hm
  refine ⟨?_,rfl⟩
  have h := Int.emod_add_mul_ediv x (n / (n.gcd d : ℤ))
  rw [hm, ← hd, Int.emod_add_mul_ediv] at h
  exact h.symm

/-- For 0 < d ≤ L and |r| ≤ 4L, each fixed d therefore allows at
most 9L values of x in the standard residue interval. -/
theorem code_bounds {d r L : ℤ} (hx : 0 ≤ x) (hxn : x < n)
    (hd : 0 < d) (hdL : d ≤ L) (hr : |r| ≤ 4*L) :
    -(4*L) ≤ code n d x r ∧ code n d x r < 5*L := by
  have hg := Int.le_of_dvd hd (Int.gcd_dvd_right n d)
  have hl := digit (d := d) hx hxn
  rw [abs_le] at hr
  unfold code
  omega

#print axioms code_injective
#print axioms code_bounds
#print axioms diff
#print axioms parallel
#print axioms collinear
#print axioms same_step
#print axioms short_step
#print axioms box_collinear

end FirstPrimes.CompositeLine
