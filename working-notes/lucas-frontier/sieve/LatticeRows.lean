import LatticeTransfer
import CyclicExtraction

/-! From the lattice comparison to the unsummed dyadic rows.
An additive coordinate map for each primitive root need only intertwine
the actions of S and T. No formula for a quotient is assumed.

Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.LatticeRows
open Finset LatticeDigit CyclicExtraction LiftRows FiniteTwo SplitFamilies

variable {k R A K : Type} [CommRing k] [CommRing R] [CharP R 2]
    [CommRing A] [Field K] [CharP K 2]
    {e M N a D₀ l j : ℕ} {C : LatticeDigit.Coordinates k R} {T : R}
    {double delta pure : Bool} {t : K}

/-- The monomial or pair of monomials for c, multiplied by S^l z^j,
with z = T^(M/N). -/
def X (S T : R) (M N e : ℕ) (double delta : Bool) (l j : ℕ) : R :=
  T^((M/N)*j) * S^l * (if double then S^(e/4) + S^(3*(e/4))
    else S^(if delta then e/2 else 0))

def second (S T : R) (pure : Bool) : R :=
  if pure then S^3*T else S*T^2

def offset (R : Type) [CommRing R] (pure : Bool) : R := if pure then 1 else 0

/-- The trace identity here concerns arbitrary x, independently of any
test unit. The chart away from primitive t may be chosen arbitrarily. -/
structure Chart (C : LatticeDigit.Coordinates k R) (K : Type) [Field K] [CharP K 2]
    (M e : ℕ) [NeZero e] (T : R) where
  half : C.b = e/2
  coeff : K → R →+ (ZMod e → K)
  one : ∀ t ∈ primitiveRoots M K, coeff t 1 = impulse
  shift : ∀ t ∈ primitiveRoots M K, ∀ x i, coeff t (x*C.S) i = coeff t x (i-1)
  scalar : ∀ t ∈ primitiveRoots M K, ∀ x i, coeff t (x*T) i = t*coeff t x i
  trace : ∀ x, ZMod.castHom (dvd_refl 2) K (C.L (x*C.S^C.b)) =
    ∑ t ∈ primitiveRoots M K, coeff t x (↑C.b)

variable [NeZero e] (H : Chart C K M e T)
include H

omit [CharP R 2] in
theorem monomial (ht : t ∈ primitiveRoots M K) (N l j : ℕ) (double delta : Bool) :
    H.coeff t (X C.S T M N e double delta l j) =
      applyC l double delta (t^((M/N)*j)) impulse := by
  have scalar (r : ℕ) (i) : H.coeff t (T^r) i = t^r * impulse i := by
    induction r with
    | zero => rw [pow_zero,H.one t ht,pow_zero,one_mul]
    | succ r ih => rw [pow_succ T r,H.scalar t ht,ih,pow_succ' t r,mul_assoc]
  have shift (x : R) (r : ℕ) (i) :
      H.coeff t (x*C.S^r) i = H.coeff t x (i-↑r) := by
    induction r generalizing i with
    | zero => simp
    | succ r ih =>
      rw [pow_succ C.S r,← mul_assoc,H.shift t ht,ih,Nat.cast_succ r,
        add_comm _ (1 : ZMod e),sub_add_eq_sub_sub]
  have mon (r : ℕ) (i) :
      H.coeff t (T^((M/N)*j)*C.S^l*C.S^r) i =
        t^((M/N)*j)*impulse (i-(↑l : ZMod e)-(↑r : ZMod e)) := by
    rw [shift,shift,scalar,sub_right_comm]
  funext i
  cases double
  · simp only [X,applyC,Bool.false_eq_true,if_false,mon]
  · simp only [X,applyC,if_true,mul_add,map_add,Pi.add_apply,mon]

/-- Rather than separately assuming inverses of the two binomials,
recover 1/(1+d) as 1+y from (1+d)y=d in characteristic two. -/
theorem divide {d y : R} {u : K} {r : ZMod e}
    (hy : (1+d)*y = d)
    (act : ∀ x i, H.coeff t (x*d) i = u*H.coeff t x (i-r)) (x : R) :
    Division r u (H.coeff t x) (H.coeff t (x*(1+y))) ∧
    ∀ i, H.coeff t (x*y) i = u*H.coeff t (x*(1+y)) (i-r) := by
  have eq : (1+y)*d = y := by
    rw [add_mul,one_mul,mul_comm y d]
    rw [add_mul,one_mul] at hy
    calc d + d*y = (y+d*y) + d*y := congrArg (· + d*y) hy.symm
         _ = y := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have val (i) : H.coeff t (x*y) i = u*H.coeff t (x*(1+y)) (i-r) := by
    rw [← act,mul_assoc,eq]
  refine ⟨?_,val⟩
  intro i
  rw [← val,mul_add,mul_one,map_add,Pi.add_apply,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem component (ht : t ∈ primitiveRoots M K) {y z : R}
    (hy : (1+second C.S T pure)*y = second C.S T pure)
    (hz : (1+C.S*T)*z = C.S*T) (N l j : ℕ) (double delta : Bool) :
    Value e l double delta pure (t^((M/N)*j)) t
      (H.coeff t (X C.S T M N e double delta l j * (offset R pure + y + z)) (↑C.b)) := by
  let x := X C.S T M N e double delta l j
  have act (x i) : H.coeff t (x*(C.S*T)) i = t*H.coeff t x (i-1) := by
    rw [← mul_assoc,H.scalar t ht,H.shift t ht]
  obtain ⟨hb,eb⟩ := divide H hz act x
  unfold Value
  rw [← monomial H ht N l j double delta]
  refine ⟨H.coeff t (x*(1+z)),H.coeff t (x*(1+y)),hb,?_⟩
  cases pure
  · have act₂ (x i) : H.coeff t (x*second C.S T false) i = t^2*H.coeff t x (i-1) := by
      change H.coeff t (x*(C.S*T^2)) i = _
      rw [pow_two,← mul_assoc C.S,← mul_assoc,H.scalar t ht,act,pow_two,mul_assoc]
    obtain ⟨hc,ec⟩ := divide H hy act₂ x
    simp only [Bool.false_eq_true,if_false,offset,zero_add]
    refine ⟨hc,?_⟩
    rw [H.half,add_comm y z,mul_add,map_add,Pi.add_apply,eb,ec]
  · have act₃ (x i) : H.coeff t (x*second C.S T true) i = t*H.coeff t x (i-3) := by
      change H.coeff t (x*(C.S^3*T)) i = _
      rw [← mul_assoc,H.scalar t ht,show C.S ^ 3 = C.S * C.S * C.S by ring,
          ← mul_assoc,← mul_assoc,H.shift t ht,H.shift t ht,H.shift t ht,
          show i-1-1-1 = i-3 by ring]
    obtain ⟨hc,ec⟩ := divide H hy act₃ x
    simp only [if_true,offset]
    refine ⟨hc,?_⟩
    rw [H.half,add_assoc,add_comm y z,mul_add,mul_one,mul_add,map_add,map_add,
      Pi.add_apply,Pi.add_apply,eb,ec]

omit H

/-- Quantify over all admissible differences. -/
def Differences (S T : R) (M N a : ℕ) (double delta : Bool) (P : R → Prop) : Prop :=
  let e := max 4 (2^a)
  ∀ l j l' j' : ℕ, allowed a e double l → j.Coprime N →
    allowed a e double l' → j'.Coprime N →
    P (X S T M N e double delta l j - X S T M N e double delta l' j')

theorem base_row (a : ℕ) (double : Bool) :
    ∃ l, allowed a (max 4 (2^a)) double l := by
  unfold allowed
  by_cases ha : a = 0
  · exact ⟨0,by rw [if_pos ha]⟩
  by_cases hb : a = 1
  · exact ⟨2,by rw [if_neg ha,if_pos hb]⟩
  refine ⟨1,?_⟩
  rw [if_neg ha,if_neg hb]
  exact ⟨by decide, by split <;> omega⟩

local instance period_ne (a : ℕ) : NeZero (max 4 (2^a)) := ⟨by omega⟩

variable (J : Chart C K M (max 4 (2^a)) T)
include J

/-- The common value need not vanish. Compare with just one fixed
admissible row. The chart trace then transfers equality to K. -/
theorem data {y z : R}
    (hy : (1+second C.S T (decide (N=1)))*y = second C.S T (decide (N=1)))
    (hz : (1+C.S*T)*z = C.S*T)
    (vanish : Differences C.S T M N a double delta
      (fun d => C.L (d*C.S^C.b*(offset R (decide (N=1)) + y + z)) = 0)) :
    Data K M N a double delta := by
  let g := offset R (decide (N=1)) + y + z
  let x := X C.S T M N (max 4 (2^a)) double delta
  obtain ⟨l₀,h₀⟩ := base_row a double
  refine ⟨ZMod.castHom (dvd_refl 2) K (C.L (x l₀ 1*g*C.S^C.b)),?_⟩
  intro l hl j hj
  refine ⟨fun t => J.coeff t (x l j*g) (↑C.b),?_,?_⟩
  · intro t ht
    exact component J ht hy hz N l j double delta
  · have eq : C.L ((x l j - x l₀ 1)*C.S^C.b*g) = 0 :=
      vanish l j l₀ 1 hl hj h₀ (by simp)
    rw [mul_right_comm,sub_mul,sub_mul,map_sub,sub_eq_zero] at eq
    rw [← J.trace,eq]

omit J

variable (G : Chart C K (conductor N D₀) (max 4 (2^a)) T)
include G

theorem contradiction [NeZero N] (on : Odd N) (hd : D₀ = 1 ∨ D₀ = 3)
    (lo : firstIndex double ≤ 2^a*N)
    (root : ∃ t : K, IsPrimitiveRoot t (conductor N D₀)) {y z : R}
    (hy : (1+second C.S T (decide (N=1)))*y = second C.S T (decide (N=1)))
    (hz : (1+C.S*T)*z = C.S*T)
    (vanish : Differences C.S T (conductor N D₀) N a double delta
      (fun d => C.L (d*C.S^C.b*(offset R (decide (N=1)) + y + z)) = 0)) :
    False :=
  CyclicExtraction.impossible on hd lo root (data G hy hz vanish)

omit G

/-- A quotient presentation, including the alternate prefactor S⁻¹. -/
def TestUnit (S T V : R) (pure : Bool) : Prop :=
  ∃ p, (if pure then p*S = 1 else ∃ j : ℕ, p = T^j) ∧
       V*(1+S*T) = p*(1+second S T pure)

/-- Derive the logarithmic derivative, including the derivative of the
prefactor, from the two binomial identities alone. -/
theorem test_log {V : R} (ht : ∃ r : ℕ, T^(2*r+1) = 1)
    (unit₁ : IsUnit (1+C.S*T)) (unit₂ : IsUnit (1+second C.S T pure))
    (test : TestUnit C.S T V pure) :
    IsUnit V ∧ ∃ y z,
      (1+second C.S T pure)*y = second C.S T pure ∧ (1+C.S*T)*z = C.S*T ∧
      C.D.d V = V*(offset R pure + y + z) := by
  obtain ⟨r,hr⟩ := ht
  obtain ⟨p,hp,hv⟩ := test
  obtain ⟨hu,sq⟩ := LocalSplit.oddSquare hr
  have dt : C.D.d T = 0 := by
    exact (congrArg C.D.d sq).trans (C.D.square _)
  have pref : IsUnit p ∧ C.D.d p = p*offset R pure := by
    cases pure
    · simp only [Bool.false_eq_true,if_false] at hp
      obtain ⟨j,rfl⟩ := hp
      refine ⟨hu.pow j,?_⟩
      have e : T^j = ((T^(r+1))^j)^2 := by
        rw [← pow_mul,mul_comm j,pow_mul,← sq]
      rw [e,C.D.square,offset,if_neg (by decide),mul_zero]
    · simp only [if_true] at hp
      have hs : IsUnit C.S := isUnit_of_mul_isUnit_right (x:=p) (by rw [hp]; exact isUnit_one)
      refine ⟨isUnit_of_mul_isUnit_left (y:=C.S) (by rw [hp]; exact isUnit_one),?_⟩
      have de := congrArg C.D.d hp
      rw [C.D.prod,C.variableS,C.D.one,CharTwo.add_eq_zero] at de
      rw [offset,if_pos rfl,mul_one]
      exact hs.mul_left_inj.mp de
  have first : C.D.d (C.S*T) = C.S*T := by
    rw [C.D.prod,C.variableS,dt,mul_zero,add_zero]
  have other : C.D.d (second C.S T pure) = second C.S T pure := by
    cases pure
    · change C.D.d (C.S*T^2) = C.S*T^2
      rw [C.D.prod,C.variableS,C.D.square,mul_zero,add_zero]
    · change C.D.d (C.S^3*T) = C.S^3*T
      rw [C.D.prod,dt,mul_zero,add_zero,show C.S^3 = C.S*C.S^2 by ring,
        C.D.prod,C.variableS,C.D.square,mul_zero,add_zero]
  have uv : IsUnit V := isUnit_of_mul_isUnit_left (y:=1+C.S*T) (by
    rw [hv]; exact pref.1.mul unit₂)
  obtain ⟨y,hy⟩ := (unit₂.dvd : (1+second C.S T pure) ∣ second C.S T pure)
  obtain ⟨z,hz⟩ := (unit₁.dvd : (1+C.S*T) ∣ C.S*T)
  exact ⟨uv,y,z,hy.symm,hz.symm,
    logarithm C.D unit₁ other first pref.2 hv hy.symm hz.symm⟩

/-- Two weight comparisons for the same lift suffice. The auxiliary
weight W and the multiplier m can vary with the pair of rows. -/
def Comparisons (C : LatticeDigit.Coordinates k R) (U : C.Lift A)
    (T V : R) (M N a : ℕ) (double delta : Bool) : Prop :=
  Differences C.S T M N a double delta (fun d =>
    ∃ (x : A) (W m : R), IsUnit W ∧ U.π x*m = d ∧
      C.NormTest U W m x ∧ C.NormTest U (W*V) m x)

include G

theorem norm_contradiction [NeZero N] (on : Odd N) (hd : D₀ = 1 ∨ D₀ = 3)
    (lo : firstIndex double ≤ 2^a*N)
    (root : ∃ t : K, IsPrimitiveRoot t (conductor N D₀))
    {V : R} (U : C.Lift A) (ht : ∃ r : ℕ, T^(2*r+1) = 1)
    (unit₁ : IsUnit (1+C.S*T)) (unit₂ : IsUnit (1+second C.S T (decide (N=1))))
    (test : TestUnit C.S T V (decide (N=1)))
    (cmp : Comparisons C U T V (conductor N D₀) N a double delta) : False := by
  obtain ⟨hv,y,z,hy,hz,hg⟩ := test_log ht unit₁ unit₂ test
  apply contradiction G on hd lo root hy hz (delta:=delta)
  intro l j l' j' hl hj hl' hj'
  obtain ⟨x,W,m,hw,eq,h,h'⟩ := cmp l j l' j' hl hj hl' hj'
  rw [← eq,mul_right_comm (U.π x) m]
  exact C.transfer U hw hv hg h h'

omit G

/-- A faithful system of coefficient maps suffices to *prove*
invertibility of the binomials, including the alternate cubic one. -/
def Faithful (P : Chart C K M e T) : Prop :=
  ∀ x, (∀ t ∈ primitiveRoots M K, P.coeff t x = 0) → x = 0

include H

omit [CharP R 2] in
theorem period (hf : Faithful H) : T^M = 1 := by
  apply sub_eq_zero.mp
  apply hf
  intro t ht
  rw [map_sub,sub_eq_zero]
  funext i
  have step (r : ℕ) : H.coeff t (T^r) i = t^r * H.coeff t 1 i := by
    induction r with
    | zero => rw [pow_zero,pow_zero,one_mul]
    | succ r ih => rw [pow_succ T,H.scalar t ht,ih,pow_succ' t,mul_assoc]
  rw [step,(isPrimitiveRoot_of_mem_primitiveRoots ht).pow_eq_one,one_mul]

omit [CharP R 2] in
theorem unit [Finite R] (hf : Faithful H) {d : R} {r : ZMod e} {u : K → K}
    (den : ∀ t ∈ primitiveRoots M K, 1+(u t)^e ≠ 0)
    (act : ∀ t ∈ primitiveRoots M K, ∀ x i, H.coeff t (x*d) i = u t*H.coeff t x (i-r)) :
    IsUnit (1+d) := by
  have inj : Function.Injective (fun x => x*(1+d)) := by
    intro x y eq
    have zero : (x-y)*(1+d) = 0 := by rw [sub_mul]; exact sub_eq_zero.mpr eq
    apply sub_eq_zero.mp
    apply hf
    intro t ht
    have div : Division r (u t) 0 (H.coeff t (x-y)) := by
      intro i
      rw [← act t ht]
      have f := congrArg (fun z => H.coeff t z i) zero
      simpa only [mul_add,mul_one,map_add,Pi.add_apply,map_zero] using f
    exact CyclicExtraction.unique (den t ht) div (by intro i; simp)
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj 1
  change x*(1+d) = 1 at hx
  exact isUnit_of_mul_isUnit_right (x:=x) (by rw [hx]; exact isUnit_one)

omit [CharP R 2] in
theorem bins [Finite R] (hf : Faithful H) (om : Odd M) (hm : 1 < M)
    (cp : M.Coprime e) (pure : Bool) :
    IsUnit (1+C.S*T) ∧ IsUnit (1+second C.S T pure) := by
  have den (t : K) (ht : t ∈ primitiveRoots M K) : 1+t^e ≠ 0 :=
    LargeTwo.denom_ne (isPrimitiveRoot_of_mem_primitiveRoots ht) hm cp
  have act (t : K) (ht : t ∈ primitiveRoots M K) (x i) :
      H.coeff t (x*(C.S*T)) i = t*H.coeff t x (i-1) := by
    rw [← mul_assoc,H.scalar t ht,H.shift t ht]
  refine ⟨unit H hf (u:=fun t => t) (r:=1) den act,?_⟩
  cases pure
  · apply unit H hf (u:=fun t => t^2) (r:=1)
    · intro t ht
      exact LargeTwo.denom_ne ((isPrimitiveRoot_of_mem_primitiveRoots ht).pow_of_coprime 2
        (Nat.coprime_two_left.mpr om)) hm cp
    · intro t ht x i
      change H.coeff t (x*(C.S*T^2)) i = _
      rw [pow_two,← mul_assoc C.S,← mul_assoc,H.scalar t ht,act t ht,pow_two,mul_assoc]
  · apply unit H hf (u:=fun t => t) (r:=3) den
    intro t ht x i
    change H.coeff t (x*(C.S^3*T)) i = _
    rw [← mul_assoc,H.scalar t ht,show C.S ^ 3 = C.S * C.S * C.S by ring,
        ← mul_assoc,← mul_assoc,H.shift t ht,H.shift t ht,H.shift t ht,
        show i-1-1-1 = i-3 by ring]

/-- Joint faithfulness follows from ideal kernels. Indeed the trace
detects all products and the lattice probes then detect every coefficient. -/
theorem faithful (U : C.Lift A)
    (stable : ∀ t ∈ primitiveRoots M K, ∀ x y, H.coeff t x = 0 → H.coeff t (x*y) = 0) :
    Faithful H := by
  have sq : C.S^C.b * C.S^C.b = 1 := by
    rw [← U.red,← pow_two,← map_pow,U.sq,map_neg,map_one,CharTwo.neg_eq]
  intro x hx
  have zero (y : R) : C.L (x*y) = 0 := by
    have h := H.trace (x*y*C.S^C.b)
    rw [mul_assoc (x*y),sq,mul_one] at h
    apply (ZMod.castHom (dvd_refl 2) K).injective
    rw [map_zero,h]
    apply sum_eq_zero
    intro t ht
    rw [stable t ht _ _ (stable t ht _ _ (hx t ht))]
    rfl
  have co (i : ℕ) (hi : i < C.b+C.b) : C.coeff x i = 0 := by
    apply C.perfect
    intro d
    rw [← C.read x i hi d,zero]
  rw [C.expand x]
  apply sum_eq_zero
  intro i hi
  rw [co i (mem_range.mp hi),map_zero,zero_mul]

omit H
include G

/-- Conditional contradiction directly from the pair of norm tests.
Finiteness and the component kernels imply the two unit conditions. -/
theorem no_comparisons [NeZero N] [Finite R] (on : Odd N) (hd : D₀ = 1 ∨ D₀ = 3)
    (lo : firstIndex double ≤ 2^a*N)
    (root : ∃ t : K, IsPrimitiveRoot t (conductor N D₀))
    {V : R} (U : C.Lift A)
    (stable : ∀ t ∈ primitiveRoots (conductor N D₀) K, ∀ x y,
      G.coeff t x = 0 → G.coeff t (x*y) = 0)
    (test : TestUnit C.S T V (decide (N=1))) :
    ¬ Comparisons C U T V (conductor N D₀) N a double delta := by
  have facts : Odd (conductor N D₀) ∧ 1 < conductor N D₀ := by
    by_cases h : N = 1
    · rw [conductor,if_pos h]
      decide
    rw [conductor,if_neg h]
    have od : Odd D₀ := by rcases hd with rfl|rfl <;> decide
    have om := Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr
      (on.mul od)).of_dvd_left (Nat.lcm_dvd_mul _ _))
    exact ⟨om,lt_of_lt_of_le (by have := on.pos; omega : 1 < N)
      (Nat.le_of_dvd om.pos (Nat.dvd_lcm_left _ _))⟩
  have cp : (conductor N D₀).Coprime (max 4 (2^a)) := by
    rcases le_total 4 (2^a) with le|le
    · rw [max_eq_right le]
      exact (Nat.coprime_two_right.mpr facts.1).pow_right a
    · rw [max_eq_left le]
      exact (Nat.coprime_two_right.mpr facts.1).pow_right 2
  have hf := faithful G U stable
  obtain ⟨h₁,h₂⟩ := bins G hf facts.1 facts.2 cp (decide (N=1))
  have ht := period G hf
  obtain ⟨r,hr⟩ := facts.1
  rw [hr] at ht
  exact fun cmp => norm_contradiction G on hd lo root U ⟨r,ht⟩ h₁ h₂ test cmp


omit G
include H

omit [CharP R 2] in
/-- It suffices to check stability for scalar multiplication. All powers
of S act by cyclic shifts, and expansion handles every other factor. -/
theorem stable_of_scalar (ht : t ∈ primitiveRoots M K)
    (scalar : ∀ x d, H.coeff t x = 0 → H.coeff t (x*C.f d) = 0)
    (x y : R) (hx : H.coeff t x = 0) : H.coeff t (x*y) = 0 := by
  have shift (z : R) (hz : H.coeff t z = 0) (j : ℕ) : H.coeff t (z*C.S^j) = 0 := by
    induction j with
    | zero => rw [pow_zero,mul_one,hz]
    | succ j ih =>
      funext i
      rw [pow_succ,← mul_assoc,H.shift t ht,ih]
      rfl
  rw [C.expand y,mul_sum,map_sum]
  apply sum_eq_zero
  intro j _
  rw [← mul_assoc]
  exact shift _ (scalar _ _ hx) _

omit H

omit [CharP R 2] in
/-- In particular no extra finiteness assumption on the full ring is
needed once its base k is finite. -/
theorem finite_of_base (P : LatticeDigit.Coordinates k R) [Finite k] : Finite R := by
  let v : R → Fin (P.b + P.b) → k := fun x i => P.coeff x i
  apply Finite.of_injective v
  intro x y h
  have eq (i : ℕ) (hi : i < P.b+P.b) : P.coeff x i = P.coeff y i :=
    congrFun h ⟨i,hi⟩
  rw [P.expand x,P.expand y]
  apply sum_congr rfl
  intro i hi
  rw [eq i (mem_range.mp hi)]

#print axioms component
#print axioms data
#print axioms contradiction
#print axioms test_log
#print axioms norm_contradiction
#print axioms faithful
#print axioms bins
#print axioms no_comparisons
#print axioms stable_of_scalar
#print axioms finite_of_base
end FirstPrimes.LatticeRows
