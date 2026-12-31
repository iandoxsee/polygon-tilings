import LatticeRows
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.CharP.Algebra

/-! Explicit lattice coordinates in k[S]/(S^e−1) for every positive even e.
The algebra is the group ring of the additive group Z/eZ. Differentiating
a basis monomial uses its exponent modulo two. This makes the product
rule valid across the wrap at e.

Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.CyclicCoordinates
open Finset AddMonoidAlgebra LatticeDigit LatticeRows
noncomputable section

abbrev RingE (k : Type) [CommRing k] (e : ℕ) := AddMonoidAlgebra k (ZMod e)

variable {k : Type} [CommRing k] {e : ℕ}

instance binary [CharP k 2] : CharP (RingE k e) 2 := by
  apply charP_of_injective_ringHom (f:=singleZeroRingHom) _ 2
  intro x y eq
  have h := congrArg (fun a : RingE k e => a 0) eq
  simpa only [singleZeroRingHom_apply,single_apply,if_true] using h

def S (k : Type) [CommRing k] (e : ℕ) : RingE k e := single 1 1

def index (i : ZMod e) : RingE k e →+ k where
  toFun x := x i
  map_add' _ _ := rfl
  map_zero' := rfl

theorem power (j : ℕ) : S k e ^ j = single (j : ZMod e) (1:k) := by
  rw [S,single_pow,nsmul_eq_mul,mul_one,one_pow]

theorem component (j : ℕ) (d : k) :
    singleZeroRingHom d * S k e ^ j = single (j : ZMod e) d := by
  rw [singleZeroRingHom_apply,power,single_mul_single,zero_add,mul_one]

variable [NeZero e]

theorem expansion (x : RingE k e) :
    x = ∑ j ∈ range e, singleZeroRingHom (x j) * S k e ^ j := by
  apply AddMonoidAlgebra.ext
  intro i
  change index i x = index i _
  rw [map_sum, sum_eq_single_of_mem i.val (mem_range.mpr (ZMod.val_lt i))]
  · rw [component,ZMod.natCast_zmod_val]
    change x i = (single i (x i)) i
    rw [single_apply,if_pos rfl]
  · intro j hj ne
    have diff : (j : ZMod e) ≠ i := by
      intro eq
      apply ne
      rw [← eq,ZMod.val_cast_of_lt (mem_range.mp hj)]
    rw [component]
    change (single (j : ZMod e) (x j)) i = 0
    rw [single_apply,if_neg diff]

variable [CharP k 2]

def deriv (he : 2 ∣ e) : RingE k e →+ RingE k e where
  toFun x := Finsupp.equivFunOnFinite.symm (fun i => ZMod.castHom he k i * x i)
  map_zero' := by
    apply AddMonoidAlgebra.ext
    intro i
    change ZMod.castHom he k i * 0 = 0
    rw [mul_zero]
  map_add' x y := by
    apply AddMonoidAlgebra.ext
    intro i
    exact mul_add (ZMod.castHom he k i) (x i) (y i)

theorem deriv_apply (he : 2 ∣ e) (x : RingE k e) (i : ZMod e) :
    deriv he x i = ZMod.castHom he k i * x i := rfl

theorem deriv_single (he : 2 ∣ e) (j : ZMod e) (d : k) :
    deriv he (single j d) = single j (ZMod.castHom he k j*d) := by
  apply AddMonoidAlgebra.ext
  intro i
  rw [deriv_apply,single_apply,single_apply]
  split
  · subst i; rfl
  · exact mul_zero _

theorem leibniz (he : 2 ∣ e) (x y : RingE k e) :
    deriv he (x*y) = deriv he x*y + x*deriv he y := by
  rw [expansion y,mul_sum,map_sum,mul_sum,map_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [component,deriv_single]
  apply AddMonoidAlgebra.ext
  intro i
  change _ = (_ * single (j : ZMod e) (y j)) i + (x * _) i
  rw [deriv_apply,mul_single_apply,mul_single_apply,mul_single_apply,deriv_apply,map_add (ZMod.castHom he k),map_neg (ZMod.castHom he k)]
  ring

def euler (he : 2 ∣ e) : Euler (RingE k e) where
  d := deriv he
  prod := leibniz he

def probe (e j : ℕ) (d : k) : RingE k e := single (-(j : ZMod e)) d

omit [NeZero e] [CharP k 2] in
theorem square_probe (j : ℕ) (d : k) :
    (probe e j d)^2 = probe e (2*j) (d^2) := by
  rw [probe,probe,pow_two,single_mul_single,pow_two,Nat.cast_mul,Nat.cast_ofNat,two_mul,neg_add]

omit [NeZero e] [CharP k 2] in
theorem adjoint (x : RingE k e) (j : ℕ) (d : k) :
    (x*probe e j d) 0 = x j*d := by
  rw [probe,mul_single_apply,neg_neg,zero_add]

/-- Input for the odd part. No condition on the S variable is assumed. -/
structure TraceData (k : Type) [CommRing k] where
  tr : k →+ ZMod 2
  perfect : ∀ a, (∀ d, tr (a*d) = 0) → a = 0
  frob : ∀ a, tr (a^2) = tr a
  surj : ∀ d : k, ∃ a, a^2 = d
  inj : ∀ a d : k, a^2 = d^2 → a = d

omit [NeZero e] in
theorem half (he : 2 ∣ e) : e/2+e/2 = e := by omega

omit [NeZero e] in
theorem half_neg (he : 2 ∣ e) : -(↑(e/2) : ZMod e) = ↑(e/2) := by
  apply neg_eq_of_add_eq_zero_right
  rw [← Nat.cast_add,half he,ZMod.natCast_self]

def coordinates (B : TraceData k) (he : 2 ∣ e) : Coordinates k (RingE k e) where
  b := e/2
  S := S k e
  f := singleZeroRingHom
  coeff x j := x j
  tr := B.tr
  L := B.tr.comp (index 0)
  D := euler he
  probe := probe e
  perfect := B.perfect
  frob := B.frob
  surj := B.surj
  inj := B.inj
  read x j _ d := congrArg B.tr (adjoint x j d)
  readSq x j _ d := by rw [square_probe]; exact congrArg B.tr (adjoint x _ _)
  wrap j _ d := by
    rw [square_probe,square_probe,show 2*(e/2+j)=e+2*j by omega]
    unfold probe
    rw [Nat.cast_add,ZMod.natCast_self,zero_add]
  expand x := by rw [half he]; exact expansion x
  constant a := by
    change deriv he (single 0 a) = 0
    rw [deriv_single,map_zero,zero_mul,single_zero]
  variableS := by
    change deriv he (single 1 1) = _
    rw [deriv_single,map_one,mul_one]; rfl

variable {K : Type} [Field K] [CharP K 2] {M : ℕ}

structure Splitting (B : TraceData k) (K : Type) [Field K] [CharP K 2] (M : ℕ) where
  T : k
  ev : ∀ t ∈ primitiveRoots M K, k →+* K
  root : ∀ t h, ev t h T = t
  trace : ∀ x, ZMod.castHom (dvd_refl 2) K (B.tr x) =
    ∑ t ∈ (primitiveRoots M K).attach, ev t.1 t.2 x

variable {B : TraceData k} (P : Splitting B K M)
open scoped Classical

def chartCoeff (e : ℕ) (t : K) : RingE k e →+ (ZMod e → K) where
  toFun x i := if h : t ∈ primitiveRoots M K then P.ev t h (x i) else 0
  map_zero' := by
    funext i
    split
    · exact map_zero _
    · rfl
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    split
    · exact map_add _ _ _
    · exact (zero_add _).symm

omit [NeZero e] [CharP k 2] in
theorem chart_apply {t : K} (ht : t ∈ primitiveRoots M K) (x : RingE k e) (i : ZMod e) :
    chartCoeff P e t x i = P.ev t ht (x i) := dif_pos ht

def chart (he : 2 ∣ e) : Chart (coordinates B he) K M e (singleZeroRingHom P.T) where
  half := rfl
  coeff := chartCoeff P e
  one t ht := by
    funext i
    rw [chart_apply P ht]
    change P.ev t ht ((single 0 (1:k)) i) = CyclicExtraction.impulse i
    rw [single_apply,CyclicExtraction.impulse]
    by_cases h : i = 0
    · simp [h]
    · simp [h,Ne.symm h]
  shift t ht x i := by
    rw [chart_apply P ht,chart_apply P ht]
    change P.ev t ht ((x*(single 1 1 : RingE k e)) i) = _
    rw [mul_single_apply,mul_one,sub_eq_add_neg]
  scalar t ht x i := by
    rw [chart_apply P ht,chart_apply P ht,singleZeroRingHom_apply,mul_single_apply,
      neg_zero,add_zero,map_mul,P.root,mul_comm]
  trace x := by
    change ZMod.castHom (dvd_refl 2) K (B.tr ((x * (S k e)^(e/2)) 0)) =
      ∑ t ∈ primitiveRoots M K, chartCoeff P e t x (↑(e/2))
    rw [power,mul_single_apply,zero_add,half_neg he,mul_one,P.trace]
    rw [← Finset.sum_attach (primitiveRoots M K) (fun t => chartCoeff P e t x (↑(e/2)))]
    apply sum_congr rfl
    intro t _
    rw [chart_apply P t.2]

theorem stable (he : 2 ∣ e) (t : K) (ht : t ∈ primitiveRoots M K)
    (x y : RingE k e) (hx : (chart P he).coeff t x = 0) :
    (chart P he).coeff t (x*y) = 0 := by
  apply stable_of_scalar (chart P he) ht _ x y hx
  intro u d hu
  funext i
  change chartCoeff P e t (u * single 0 d) i = 0
  change chartCoeff P e t u = 0 at hu
  rw [chart_apply P ht,mul_single_apply,neg_zero,add_zero,map_mul,← chart_apply P ht,hu]
  exact zero_mul _

/-- Invert S while applying a base conjugation. -/
def bar (e : ℕ) (σ : k →+* k) : RingE k e →+* RingE k e :=
  (mapRangeRingHom (ZMod e) σ).comp (domCongr k k (AddEquiv.neg (ZMod e))).toRingEquiv.toRingHom

omit [NeZero e] [CharP k 2] in
theorem bar_apply (σ : k →+* k) (x : RingE k e) (i : ZMod e) :
    bar e σ x i = σ (x (-i)) := by
  change mapRangeRingHom (ZMod e) σ (domCongr k k (AddEquiv.neg (ZMod e)) x) i = _
  rw [mapRangeRingHom_apply,domCongr_apply]; rfl

omit [NeZero e] [CharP k 2] in
theorem bar_single (σ : k →+* k) (d : k) (i : ZMod e) :
    bar e σ (single i d) = single (-i) (σ d) := by
  change mapRangeRingHom (ZMod e) σ (domCongr k k (AddEquiv.neg (ZMod e)) (single i d)) = _
  rw [domCongr_single,mapRangeRingHom_single]; rfl

theorem bar_trace (he : 2 ∣ e) (σ : k →+* k) (hσ : ∀ x, B.tr (σ x) = B.tr x)
    (x : RingE k e) : (coordinates B he).L (bar e σ x) = (coordinates B he).L x := by
  change B.tr (bar e σ x 0) = B.tr (x 0)
  rw [bar_apply,neg_zero,hσ]

theorem bar_deriv (he : 2 ∣ e) (σ : k →+* k) (x : RingE k e) :
    bar e σ (deriv he x) = deriv he (bar e σ x) := by
  apply AddMonoidAlgebra.ext
  intro i
  rw [bar_apply,deriv_apply,deriv_apply,bar_apply,map_mul,
    map_neg (ZMod.castHom he k),CharTwo.neg_eq,ZMod.castHom_apply,
    ZMod.cast_eq_val,map_natCast]

omit [NeZero e] [CharP k 2] in
theorem bar_half (he : 2 ∣ e) (σ : k →+* k) :
    bar e σ ((S k e)^(e/2)) = (S k e)^(e/2) := by
  rw [power,bar_single,half_neg he,map_one]

#print axioms expansion
#print axioms leibniz
#print axioms coordinates
#print axioms chart
#print axioms stable
#print axioms bar_trace
#print axioms bar_deriv
#print axioms bar_half
end
end FirstPrimes.CyclicCoordinates
