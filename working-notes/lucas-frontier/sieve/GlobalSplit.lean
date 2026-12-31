import Mathlib.Algebra.Ring.CharZero
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The transfer to the full field in §2 of split-four.md.

The inputs are stated as explicit hypotheses on local symbols, a quadratic
extension and the arithmetic data of the split factors. In particular this
file does not construct Hilbert symbols or prove global reciprocity.

Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.GlobalSplit
open Finset

/-- Additive valuation on nonzero elements, with value 0 at 0 by convention.
We use the valuation of a sum only when the two nonzero inputs have
different values. -/
structure Place (K : Type) [Field K] where
  v : K → ℤ
  zero : v 0 = 0
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y
  add : ∀ {x y}, x ≠ 0 → y ≠ 0 → v x ≠ v y → v (x+y) = min (v x) (v y)

variable {K L : Type} [Field K] [Field L]

namespace Place

variable (p : Place K)

theorem one : p.v 1 = 0 := by
  have h := p.mul one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

theorem div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    p.v (x/y) = p.v x - p.v y := by
  have h := p.mul (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at h
  omega

/-- At an odd place, if two nonzero elements sum to two, either their
values agree or the smaller valuation is zero. -/
theorem alternatives {x z : K} (ht : p.v 2 = 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (he : x+z = 2) :
    p.v x = p.v z ∨ min (p.v x) (p.v z) = 0 := by
  by_cases h : p.v x = p.v z
  · exact Or.inl h
  · exact Or.inr ((p.add hx hz h).symm.trans (he ▸ ht : p.v (x+z) = 0))

theorem common_not_pos [CharZero K] {x z : K} (ht : p.v 2 = 0) (hx : x ≠ 0) (_hz : z ≠ 0)
    (he : x+z = 2) (h : p.v x = p.v z) : p.v x ≤ 0 := by
  by_contra! bad
  have two : (2:K) ≠ 0 := two_ne_zero
  have hneg : p.v (-x) = p.v x := by
    have h₁ := p.mul (neg_ne_zero.mpr hx) (neg_ne_zero.mpr hx)
    rw [neg_mul_neg, p.mul hx hx] at h₁
    omega
  have hh := p.add two (neg_ne_zero.mpr hx) (by omega)
  rw [show 2 + -x = z by rw [← he]; ring] at hh
  omega

variable [CharZero K]

/-- A nonnegative even valuation of the product makes each component even. -/
theorem evenPart {x z : K} (ht : p.v 2 = 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (he : x+z = 2) (hp : 0 ≤ p.v (x*z)) (hev : Even (p.v (x*z))) :
    Even (p.v x) := by
  rw [p.mul hx hz] at hp hev
  obtain ⟨k,hk⟩ := hev
  rcases p.alternatives ht hx hz he with h|h
  · have h₁ := p.common_not_pos ht hx hz he h
    exact ⟨0,by omega⟩
  · by_cases hh : p.v x = 0
    · exact ⟨0,by omega⟩
    · exact ⟨k,by omega⟩

/-- If the product has the same valuation for both pairs, negative
valuation forces equal half-valuations. For positive valuation the
corresponding first factors must have the same vanishing status. -/
theorem equalPart {x z y w : K} (ht : p.v 2 = 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (hy : y ≠ 0) (hw : w ≠ 0) (he : x+z = 2) (hf : y+w = 2)
    (hp : p.v (x*z) = p.v (y*w))
    (hs : 0 < p.v (x*z) → (0 < p.v x ↔ 0 < p.v y)) :
    p.v x = p.v y := by
  rw [p.mul hx hz,p.mul hy hw] at hp
  rw [p.mul hx hz] at hs
  have h := p.alternatives ht hx hz he
  have k := p.alternatives ht hy hw hf
  have m := p.common_not_pos ht hx hz he
  have l := p.common_not_pos ht hy hw hf
  omega

omit [CharZero K] in
theorem sameResidue {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : x = y ∨ 0 < p.v (x-y)) : 0 < p.v x ↔ 0 < p.v y := by
  rcases hs with rfl|hs
  · rfl
  have hneg : p.v (-y) = p.v y := by
    have h₁ := p.mul (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hy)
    rw [neg_mul_neg, p.mul hy hy] at h₁
    omega
  by_cases h : p.v x = p.v (-y)
  · omega
  · rw [sub_eq_add_neg, p.add hx (neg_ne_zero.mpr hy) h] at hs
    omega

/-- The three odd-place possibilities needed in the paper, expressed in
terms of the products and the reduction of the first factors. -/
def Profile (x z y w : K) : Prop :=
  (0 ≤ p.v (x*z) ∧ Even (p.v (x*z)) ∧ 0 ≤ p.v (y*w) ∧ Even (p.v (y*w))) ∨
  (p.v (x*z) = p.v (y*w) ∧ (0 < p.v (x*z) → x = y ∨ 0 < p.v (x-y)))

theorem evenRatio {x z y w : K} (ht : p.v 2 = 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (hy : y ≠ 0) (hw : w ≠ 0) (he : x+z = 2) (hf : y+w = 2)
    (hp : p.Profile x z y w) : Even (p.v (x/y)) := by
  rw [p.div hx hy]
  rcases hp with ⟨h,k,l,m⟩|⟨h,k⟩
  · obtain ⟨u,hu⟩ := p.evenPart ht hx hz he h k
    obtain ⟨v,hv⟩ := p.evenPart ht hy hw hf l m
    exact ⟨u-v,by omega⟩
  · have h₁ := p.equalPart ht hx hz hy hw he hf h (fun t => p.sameResidue hx hy (k t))
    exact ⟨0,by omega⟩

theorem onePlusTwo {x : K} (ht : 0 < p.v 2) (hx : 0 ≤ p.v x) :
    p.v (1+2*x) = 0 := by
  by_cases h : x = 0
  · rw [h,mul_zero,add_zero,p.one]
  have h' := p.mul two_ne_zero h
  rw [p.add one_ne_zero (mul_ne_zero two_ne_zero h) (by rw [p.one]; omega),p.one]
  omega

end Place

/-- Quadratic field data over the maximal real subfield. The norm and
trace are specified by their values after inclusion into L. -/
structure Quadratic (K L : Type) [Field K] [Field L] where
  inc : K →+* L
  conj : L →+* L
  invol : ∀ x, conj (conj x) = x
  tr : L → K
  norm : L → K
  tr_eq : ∀ x, inc (tr x) = x + conj x
  norm_eq : ∀ x, inc (norm x) = x * conj x

namespace Quadratic
variable (E : Quadratic K L)

def first (x : L) := 1+2*E.tr x
def other (x : L) := 1-2*E.tr x

theorem sum (x : L) : E.first x + E.other x = 2 := by unfold first other; ring

theorem normRotate {u : L} (hu : u*E.conj u = 1) (c : L) :
    E.norm (c*u) = E.norm c := by
  apply E.inc.injective
  rw [E.norm_eq, E.norm_eq, map_mul]
  calc
    _ = c * E.conj c * (u * E.conj u) := by ring
    _ = _ := by rw [hu,mul_one]

theorem normFirst (x : L) : E.norm (1+2*x) = E.first x + 4*E.norm x := by
  apply E.inc.injective
  unfold first
  simp only [E.norm_eq,map_add,map_mul,map_one,map_ofNat,E.tr_eq]
  ring

theorem normDifference (x : L) :
    E.norm (x-E.conj x) = 4*E.norm x - (E.tr x)^2 := by
  apply E.inc.injective
  rw [E.norm_eq, map_sub, E.invol, map_sub, map_mul, map_ofNat,
    E.norm_eq, map_pow, E.tr_eq]
  ring

theorem normNonzero {x : L} (h : x ≠ 0) : E.norm x ≠ 0 := by
  intro he
  have hh := E.norm_eq x
  rw [he,map_zero] at hh
  exact mul_ne_zero h ((map_ne_zero_iff E.conj E.conj.injective).mpr h) hh.symm

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Positivity follows from 16 times the norm being less than one at
each real embedding. This bound is independent of the root of unity. -/
theorem positive (σ : K →+* F) (hn : ∀ y, 0 ≤ σ (E.norm y))
    {x : L} (h : 16 * σ (E.norm x) < 1) :
    0 < σ (E.first x) ∧ 0 < σ (E.other x) := by
  have d := hn (x-E.conj x)
  rw [E.normDifference,map_sub,map_mul,map_ofNat,map_pow] at d
  unfold first other
  simp only [map_add,map_mul,map_one,map_ofNat,map_sub]
  constructor
  · nlinarith [sq_nonneg (2 * σ (E.tr x) + 1)]
  · nlinarith [sq_nonneg (2 * σ (E.tr x) - 1)]

end Quadratic

/-- Only multiplicativity in the first slot of the local bits is needed.
The codomain can in particular be the additive group of the binary field. -/
structure Pair (K B : Type) [Field K] [AddCommGroup B] where
  bit : K → K → B
  bitMul : ∀ {x y z}, x ≠ 0 → y ≠ 0 → z ≠ 0 → bit (x*y) z = bit x z + bit y z

variable {B : Type} [AddCommGroup B]

structure Dyadic (K B : Type) [Field K] [AddCommGroup B] extends Place K, Pair K B where
  over : 0 < v 2
  unram : ∀ {a z}, 0 ≤ v a → z ≠ 0 → v z = 0 → bit (1+4*a) z = 0

namespace Dyadic
variable [CharZero K] (p : Dyadic K B)

theorem transfer (E : Quadratic K L) {x : L} {V : K} (hv : V ≠ 0) (hu : p.v V = 0)
    (ht : 0 ≤ p.v (E.tr x)) (hn : 0 ≤ p.v (E.norm x))
    (hf : E.first x ≠ 0) (hx : 1+2*x ≠ 0) :
    p.bit (E.norm (1+2*x)) V = p.bit (E.first x) V := by
  have h0 : p.v (E.first x) = 0 := p.toPlace.onePlusTwo p.over ht
  let a := E.norm x / E.first x
  have ha : 0 ≤ p.v a := by
    unfold a
    by_cases he : E.norm x = 0
    · rw [he,zero_div,p.zero]
    rw [p.toPlace.div he hf,h0,sub_zero]
    exact hn
  have h : E.norm (1+2*x) = E.first x * (1+4*a) := by
    rw [E.normFirst]
    unfold a
    field_simp
  have nz : 1+4*a ≠ 0 := by
    intro he
    exact E.normNonzero hx (h.trans (by rw [he,mul_zero]))
  rw [h,p.bitMul hf nz hv,p.unram ha hv hu,add_zero]

end Dyadic

structure OddPlace (K B : Type) [Field K] [AddCommGroup B] extends Place K, Pair K B where
  odd : v 2 = 0
  unitBit : ∀ {a z}, a ≠ 0 → z ≠ 0 → Even (v a) → v z = 0 → bit a z = 0

structure RealPlace (K F B : Type) [Field K] [Field F] [LinearOrder F]
    [AddCommGroup B] extends Pair K B where
  emb : K →+* F
  realBit : ∀ {a z}, 0 < emb a → z ≠ 0 → bit a z = 0

/-- The finite support in the odd part may depend on both arguments.
Each lower dyadic place has its own finite fibre in L, including split
places. No equality of the number of places in the two fields is used. -/
structure Reciprocity (K L F B : Type) [Field K] [Field L] [Field F] [LinearOrder F]
    [AddCommGroup B] (E : Quadratic K L) where
  Odd : Type
  Dy : Type
  Real : Type
  dyFin : Fintype Dy
  realFin : Fintype Real
  realExists : Nonempty Real
  above : Dy → Type
  fibFin : ∀ d, Fintype (above d)
  odd : Odd → OddPlace K B
  dy : Dy → Dyadic K B
  real : Real → RealPlace K F B
  upper : ∀ d, above d → Pair L B
  posNorm : ∀ s x, 0 ≤ (real s).emb (E.norm x)
  globalLaw : ∀ a z : K, a ≠ 0 → z ≠ 0 → ∃ T : Finset Odd,
    (∀ p, p ∉ T → (odd p).bit a z = 0) ∧
    (∑ p ∈ T, (odd p).bit a z) + (∑ s, (real s).bit a z) + (∑ d, (dy d).bit a z) = 0
  projection : ∀ d x z, x ≠ 0 → z ≠ 0 →
    (dy d).bit (E.norm x) z = ∑ w, (upper d w).bit x (E.inc z)

attribute [instance] Reciprocity.dyFin Reciprocity.realFin Reciprocity.fibFin

namespace Reciprocity

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {E : Quadratic K L} (G : Reciprocity K L F B E)

/-- The chosen root Z and auxiliary coefficient c present x as cZ.
The trace and norm integrality hypotheses are only dyadic. -/
structure Input (x : L) : Prop where
  small : ∀ s, 16 * (G.real s).emb (E.norm x) < 1
  trInt : ∀ d, 0 ≤ (G.dy d).v (E.tr x)
  normInt : ∀ d, 0 ≤ (G.dy d).v (E.norm x)

structure TestUnit (V : K) : Prop where
  nz : V ≠ 0
  odd : ∀ p, (G.odd p).v V = 0
  dy : ∀ d, (G.dy d).v V = 0

variable {G} {V : K} {x y : L}

theorem Input.nonzero (hx : G.Input x) :
    E.first x ≠ 0 ∧ E.other x ≠ 0 ∧ 1+2*x ≠ 0 := by
  obtain ⟨s⟩ := G.realExists
  have h := E.positive (G.real s).emb (G.posNorm s) (hx.small s)
  refine ⟨fun z => h.1.ne' (by rw [z,map_zero]),fun z => h.2.ne' (by rw [z,map_zero]),?_⟩
  intro he
  have hn : E.norm (1+2*x) = 0 := by
    apply E.inc.injective
    rw [E.norm_eq,he,zero_mul,map_zero]
  rw [E.normFirst] at hn
  have hh := congrArg (G.real s).emb hn
  rw [map_add,map_mul,map_ofNat,map_zero] at hh
  exact (add_pos_of_pos_of_nonneg h.1 (mul_nonneg (by norm_num) (G.posNorm s x))).ne' hh

/-- Transfer the lower dyadic sum to all the upper dyadic places. -/
theorem dyadicTransfer [CharZero K] (hV : G.TestUnit V) (hx : G.Input x) :
    (∑ d, (G.dy d).bit (E.first x) V) =
      ∑ d, ∑ w, (G.upper d w).bit (1+2*x) (E.inc V) := by
  apply sum_congr rfl
  intro d _
  rw [← G.projection d _ _ hx.nonzero.2.2 hV.nz]
  exact ((G.dy d).transfer E hV.nz (hV.dy d) (hx.trInt d) (hx.normInt d)
    hx.nonzero.1 hx.nonzero.2.2).symm

variable [CharZero K]

/-- The odd and infinite terms in reciprocity vanish separately. -/
theorem dyadicZero (hV : G.TestUnit V) (hx : G.Input x) (hy : G.Input y)
    (hodd : ∀ p, (G.odd p).toPlace.Profile (E.first x) (E.other x)
      (E.first y) (E.other y)) :
    (∑ d, (G.dy d).bit (E.first x/E.first y) V) = 0 := by
  have hxy := div_ne_zero hx.nonzero.1 hy.nonzero.1
  obtain ⟨S,_,he⟩ := G.globalLaw _ _ hxy hV.nz
  have ho : (∑ p ∈ S, (G.odd p).bit (E.first x/E.first y) V) = 0 := by
    refine sum_eq_zero fun p _ => (G.odd p).unitBit hxy hV.nz ?_ (hV.odd p)
    exact (G.odd p).toPlace.evenRatio (G.odd p).odd hx.nonzero.1 hx.nonzero.2.1
      hy.nonzero.1 hy.nonzero.2.1 (E.sum x) (E.sum y) (hodd p)
  have hr : (∑ s, (G.real s).bit (E.first x/E.first y) V) = 0 := by
    refine sum_eq_zero fun s _ => (G.real s).realBit ?_ hV.nz
    rw [map_div₀]
    exact div_pos (E.positive _ (G.posNorm s) (hx.small s)).1
      (E.positive _ (G.posNorm s) (hy.small s)).1
  rwa [ho,hr,zero_add,zero_add] at he

/-- Equation (2) in split-four.md, pairwise form. -/
theorem independent (hV : G.TestUnit V) (hx : G.Input x) (hy : G.Input y)
    (hodd : ∀ p, (G.odd p).toPlace.Profile (E.first x) (E.other x)
      (E.first y) (E.other y)) :
    (∑ d, ∑ w, (G.upper d w).bit (1+2*x) (E.inc V)) =
      ∑ d, ∑ w, (G.upper d w).bit (1+2*y) (E.inc V) := by
  rw [← dyadicTransfer hV hx, ← dyadicTransfer hV hy]
  have hxy := div_ne_zero hx.nonzero.1 hy.nonzero.1
  calc
    _ = ∑ d, ((G.dy d).bit (E.first x/E.first y) V + (G.dy d).bit (E.first y) V) := by
      apply sum_congr rfl
      intro d _
      rw [← (G.dy d).bitMul hxy hy.nonzero.1 hV.nz, div_mul_cancel₀ _ hy.nonzero.1]
    _ = _ := by rw [sum_add_distrib,dyadicZero hV hx hy hodd,zero_add]

end Reciprocity

namespace Place

variable (p : Place K)

theorem neg (x : K) : p.v (-x) = p.v x := by
  by_cases hx : x = 0
  · rw [hx,neg_zero]
  have h := p.mul (neg_ne_zero.mpr hx) (neg_ne_zero.mpr hx)
  rw [neg_mul_neg,p.mul hx hx] at h
  omega

theorem integralAdd {x y : K} (hx : 0 ≤ p.v x) (hy : 0 ≤ p.v y) :
    0 ≤ p.v (x+y) := by
  by_cases h : y = 0
  · simpa [h] using hx
  by_contra! bad
  have hz : x+y ≠ 0 := by intro eq; rw [eq,p.zero] at bad; omega
  have e := p.add hz (neg_ne_zero.mpr h) (by rw [p.neg]; omega)
  rw [p.neg,add_neg_cancel_right] at e
  omega

theorem integralMul {x y : K} (hx : 0 ≤ p.v x) (hy : 0 ≤ p.v y) :
    0 ≤ p.v (x*y) := by
  by_cases h : x = 0
  · rw [h,zero_mul,p.zero]
  by_cases k : y = 0
  · rw [k,mul_zero,p.zero]
  rw [p.mul h k]
  omega

/-- Every root of unity is a unit at every finite place. -/
theorem root {x : K} {m : ℕ} (hm : 0 < m) (hr : x^m = 1) : p.v x = 0 := by
  have hx : x ≠ 0 := by intro h; rw [h,zero_pow hm.ne'] at hr; exact zero_ne_one hr
  have h (n : ℕ) : p.v (x^n) = (n:ℤ) * p.v x := by
    induction n with
    | zero => simp [p.one]
    | succ n ih =>
      rw [pow_succ,p.mul (pow_ne_zero n hx) hx,ih,Nat.cast_succ]; ring
  have he := h m
  rw [hr,p.one] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by omega)

/-- Taking a positive power cannot lower the valuation of one minus
a unit, provided the new difference is nonzero. -/
theorem powerDiff {x : K} (hx : p.v x = 0) (m : ℕ) (hy : 1-x^m ≠ 0) :
    p.v (1-x) ≤ p.v (1-x^m) := by
  have h (n : ℕ) : ∃ t, 0 ≤ p.v t ∧ 1-x^n = (1-x)*t := by
    induction n with
    | zero => exact ⟨0,le_of_eq p.zero.symm,by ring⟩
    | succ n ih =>
      obtain ⟨t,ht,he⟩ := ih
      refine ⟨1+x*t,p.integralAdd (le_of_eq p.one.symm) (p.integralMul (le_of_eq hx.symm) ht),?_⟩
      rw [pow_succ]
      calc
        _ = (1-x) + x*(1-x^n) := by ring
        _ = _ := by rw [he]; ring
  obtain ⟨t,ht,he⟩ := h m
  rw [he] at hy ⊢
  rw [p.mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  omega

/-- The two cyclotomic differences do not have to be units separately.
It is enough that their arguments are powers of one another. -/
theorem quotientUnit {x y r V : K} {a b : ℕ}
    (hx : p.v x = 0) (hy : p.v y = 0) (hr : p.v r = 0)
    (hn : 1-x ≠ 0) (hk : 1-y ≠ 0) (hu : r ≠ 0)
    (ha : x^a = y) (hb : y^b = x) (he : V*(1-x) = r*(1-y)) : p.v V = 0 := by
  have h := p.powerDiff hx a (by rwa [ha])
  have k := p.powerDiff hy b (by rwa [hb])
  rw [ha] at h
  rw [hb] at k
  have hv := left_ne_zero_of_mul (he ▸ mul_ne_zero hu hk : V*(1-x) ≠ 0)
  have eq := congrArg p.v he
  rw [p.mul hv hn,p.mul hu hk] at eq
  omega

end Place

namespace Quadratic

/-- Only the integrality test on the smaller field is needed from an
extension of an additive valuation. -/
def Above (E : Quadratic K L) (p : Place K) (w : Place L) :=
  ∀ a, 0 ≤ w.v (E.inc a) ↔ 0 ≤ p.v a

theorem Above.unit {E : Quadratic K L} {p : Place K} {w : Place L}
    (hw : E.Above p w) {V : K} (hv : V ≠ 0) (h : w.v (E.inc V) = 0) :
    p.v V = 0 := by
  have hp := (hw V).mp (le_of_eq h.symm)
  have hm : 0 ≤ p.v (1/V) := by
    apply (hw _).mp
    rw [map_div₀,map_one,w.div one_ne_zero ((map_ne_zero_iff E.inc E.inc.injective).mpr hv),
      h,w.one,sub_zero]
  rw [p.div one_ne_zero hv,p.one] at hm
  omega
end Quadratic

namespace Reciprocity
variable {F : Type} [Field F] [LinearOrder F] {E : Quadratic K L}
    {G : Reciprocity K L F B E}

/-- V=t^j (1−S t²)/(1−S t). The arguments x=S t and y=S t²
are reciprocal powers in their cyclic group. -/
theorem testUnitOfPowers {V : K} {x y t : L} {a b m j : ℕ}
    (hm : 0 < m) (hx : x^m = 1) (ht : t^m = 1)
    (hn : 1-x ≠ 0) (hk : 1-y ≠ 0)
    (ha : x^a = y) (hb : y^b = x) (he : E.inc V*(1-x) = t^j*(1-y))
    (ho : ∀ s, ∃ w, E.Above (G.odd s).toPlace w)
    (hd : ∀ d, ∃ w, E.Above (G.dy d).toPlace w) : G.TestUnit V := by
  have hr : (t^j)^m = 1 := by rw [← pow_mul,mul_comm,pow_mul,ht,one_pow]
  have hy : y^m = 1 := by rw [← ha, ← pow_mul,mul_comm,pow_mul,hx,one_pow]
  have hu : t^j ≠ 0 := by intro h; rw [h,zero_pow hm.ne'] at hr; exact zero_ne_one hr
  have hv : V ≠ 0 := by
    intro h
    rw [h,map_zero,zero_mul] at he
    exact mul_ne_zero hu hk he.symm
  have h (p : Place K) (hp : ∃ w, E.Above p w) : p.v V = 0 := by
    obtain ⟨w,hw⟩ := hp
    exact hw.unit hv (w.quotientUnit (w.root hm hx) (w.root hm hy)
      (w.root hm hr) hn hk hu ha hb he)
  exact ⟨hv,fun s => h _ (ho s),fun d => h _ (hd d)⟩

/-- Specialize to the paper's roots of unity Z, given dyadic integrality
of c and its conjugate. -/
theorem inputOfRoot {c Z : L} {m : ℕ} (hm : 0 < m) (hz : Z^m = 1)
    (hbar : Z*E.conj Z = 1) (hs : ∀ s, 16 * (G.real s).emb (E.norm c) < 1)
    (hc : ∀ d, ∃ w, E.Above (G.dy d).toPlace w ∧ 0 ≤ w.v c ∧ 0 ≤ w.v (E.conj c)) :
    G.Input (c*Z) := by
  have hints (d : G.Dy) :
      0 ≤ (G.dy d).v (E.tr (c*Z)) ∧ 0 ≤ (G.dy d).v (E.norm (c*Z)) := by
    obtain ⟨w,hw,h₁,h₂⟩ := hc d
    have a := w.integralMul h₁ (le_of_eq (w.root hm hz).symm)
    have hzc : E.conj Z ^ m = 1 := by rw [← map_pow,hz,map_one]
    have b : 0 ≤ w.v (E.conj (c*Z)) := by
      rw [map_mul]
      exact w.integralMul h₂ (le_of_eq (w.root hm hzc).symm)
    constructor
    · apply (hw _).mp
      rw [E.tr_eq]
      exact w.integralAdd a b
    · apply (hw _).mp
      rw [E.norm_eq]
      exact w.integralMul a b
  exact ⟨fun s => by rw [E.normRotate hbar]; exact hs s,
    fun d => (hints d).1,fun d => (hints d).2⟩

/-- Equation (2) as constancy over the family of labels i=(l,j). -/
theorem fullSum [CharZero K] [IsStrictOrderedRing F] {I : Type}
    (c : L) (Z : I → L) {V : K} (hV : G.TestUnit V)
    {m : ℕ} (hm : 0 < m) (hz : ∀ i, Z i ^ m = 1)
    (hbar : ∀ i, Z i * E.conj (Z i) = 1)
    (hs : ∀ s, 16 * (G.real s).emb (E.norm c) < 1)
    (hc : ∀ d, ∃ w, E.Above (G.dy d).toPlace w ∧ 0 ≤ w.v c ∧ 0 ≤ w.v (E.conj c))
    (hp : ∀ i j p, (G.odd p).toPlace.Profile (E.first (c*Z i)) (E.other (c*Z i))
      (E.first (c*Z j)) (E.other (c*Z j))) :
    ∀ i j, (∑ d, ∑ w, (G.upper d w).bit (1+2*(c*Z i)) (E.inc V)) =
      ∑ d, ∑ w, (G.upper d w).bit (1+2*(c*Z j)) (E.inc V) := by
  intro i j
  exact independent hV (inputOfRoot hm (hz i) (hbar i) hs hc)
    (inputOfRoot hm (hz j) (hbar j) hs hc) (hp i j)

end Reciprocity

#print axioms Place.evenRatio
#print axioms Place.quotientUnit
#print axioms Quadratic.normFirst
#print axioms Quadratic.positive
#print axioms Dyadic.transfer
#print axioms Reciprocity.testUnitOfPowers
#print axioms Reciprocity.inputOfRoot
#print axioms Reciprocity.dyadicTransfer
#print axioms Reciprocity.dyadicZero
#print axioms Reciprocity.independent
#print axioms Reciprocity.fullSum

end FirstPrimes.GlobalSplit
