import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Nat.PrimeFin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

/-! The cyclic Fourier filter in §5 of split-four.md.

Given vanishing at the unit frequencies, first use orthogonality to
derive a zero sum over a cube indexed by *all* primes of the conductor.
At each unit input we choose the singleton-prime steps separately.
Only the cube on repeated primes survives. Its steps are independent
of that input. The rational_filter theorem gives the rational-function
evaluation identity (6), for an arbitrary function in place of B₀.

Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.FourierFilter
open Finset

variable {n : ℕ} [NeZero n] {K : Type*} [Field K] {z : K}

/-- The standard additive character, written multiplicatively. -/
def ch (z : K) (x : ZMod n) : K := z ^ x.val

omit [NeZero n] in
@[simp] theorem ch_zero (z : K) : ch z (0 : ZMod n) = 1 := by simp [ch]

theorem ch_add (hz : IsPrimitiveRoot z n) (x y : ZMod n) :
    ch z (x + y) = ch z x * ch z y := by
  have h : z ^ ((x.val + y.val) % n) = z ^ (x.val + y.val) := by
    simpa only [← hz.eq_orderOf] using pow_mod_orderOf z (x.val + y.val)
  rw [ch, ZMod.val_add, h, pow_add, ch, ch]

theorem ch_sum (hz : IsPrimitiveRoot z n) (A : Finset ℕ) (u : ℕ → ZMod n) :
    ch z (∑ p ∈ A, u p) = ∏ p ∈ A, ch z (u p) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih => rw [sum_insert hp, prod_insert hp, ch_add hz, ih]

/-- Shift the sum of a nonconstant character by one. -/
theorem orthogonality (hz : IsPrimitiveRoot z n) (x : ZMod n) (hx : x ≠ 0) :
    ∑ j : ZMod n, ch z (j*x) = 0 := by
  have e : ∑ j : ZMod n, ch z (j*x) = (∑ j : ZMod n, ch z (j*x)) * ch z x := by
    rw [sum_mul]
    symm
    apply Fintype.sum_equiv (Equiv.addRight 1)
    intro j
    change ch z (j*x) * ch z x = ch z ((j+1)*x)
    rw [add_mul, one_mul, ch_add hz]
  by_contra bad
  have h : ch z x = 1 := (mul_eq_left₀ bad).mp e.symm
  have hd := (hz.pow_eq_one_iff_dvd x.val).mp h
  exact hx (by simpa using (ZMod.natCast_eq_zero_iff x.val n).mpr hd)

def fourier (z : K) (b : ZMod n → K) (j : ZMod n) : K :=
  ∑ y, b y * ch z (j*y)

/-- Unnormalized inversion. -/
theorem inversion (hz : IsPrimitiveRoot z n) (b : ZMod n → K) (x : ZMod n) :
    (∑ j, fourier z b j * ch z (j * -x)) = b x * (n : K) := by
  simp only [fourier, sum_mul, mul_assoc, ← ch_add hz, ← mul_add, ← sub_eq_add_neg]
  rw [sum_comm, sum_eq_single_of_mem x (mem_univ x)]
  · simp [ZMod.card, mul_comm]
  · intro y _ hy
    rw [← mul_sum, orthogonality hz (y-x) (sub_ne_zero.mpr hy), mul_zero]

variable [CharP K 2]

/-- Each frequency either has zero coefficient or is invariant under one
of the chosen shifts. The full cube sum therefore vanishes. -/
theorem filter_cube (hz : IsPrimitiveRoot z n) (hn : ¬ 2 ∣ n)
    (b : ZMod n → K) (x : ZMod n) (s : Finset ℕ) (u : ℕ → ZMod n)
    (kill : ∀ j, fourier z b j = 0 ∨ ∃ p ∈ s, j*u p = 0) :
    ∑ A ∈ s.powerset, b (x + ∑ p ∈ A, u p) = 0 := by
  have hn' : (n : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K 2 n).mp hn
  apply mul_right_cancel₀ hn'
  rw [zero_mul]
  simp only [sum_mul, ← inversion hz b]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rcases kill j with zero | ⟨p,hp,k⟩
  · simp [zero]
  have vanish : ∏ q ∈ s, (1 + ch z (j * -u q)) = 0 := by
    apply prod_eq_zero hp
    rw [mul_neg, k, neg_zero, ch_zero, CharTwo.add_self_eq_zero]
  rw [prod_one_add] at vanish
  simp only [neg_add, ← sum_neg_distrib, mul_add, mul_sum, ch_add hz, ch_sum hz]
  simp only [← mul_assoc, ← mul_sum]
  rw [vanish,mul_zero]

/-- The primes whose multiplicity in n exceeds one. -/
def repeated (n : ℕ) := n.primeFactors.filter fun p => p^2 ∣ n

/-- At a singleton p the multiplier is chosen by Fermat so that the
shifted point is zero mod p. At every repeated p keep the original step. -/
def step (x : ZMod n) (p : ℕ) : ZMod n :=
  if p^2 ∣ n then ↑(n/p) else -x * (↑(n/p) : ZMod n) ^ (p-1)

omit [NeZero n] in
theorem step_order (x : ZMod n) {p : ℕ} (hp : p ∈ n.primeFactors) :
    (p : ZMod n) * step x p = 0 := by
  obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hp
  have eq : (p : ZMod n) * ↑(n/p) = 0 := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' div, ZMod.natCast_self]
  unfold step
  split
  · exact eq
  · have pos := prime.two_le
    rw [show p-1 = (p-2)+1 by omega, pow_succ, ← mul_assoc, mul_right_comm,
      ← mul_assoc, mul_right_comm _ _ (↑(n/p) : ZMod n),
      eq, zero_mul, zero_mul]

theorem nonunit_prime {j : ZMod n} (hj : ¬IsUnit j) :
    ∃ p ∈ n.primeFactors, p ∣ j.val := by
  have h : ¬ j.val.Coprime n := by
    rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  obtain ⟨p,prime,dj,dn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨prime,dn,NeZero.ne n⟩,dj⟩

/-- No condition on b at nonunit arguments is needed for the full cube. -/
theorem prime_cube (hz : IsPrimitiveRoot z n) (hn : ¬ 2 ∣ n)
    (b : ZMod n → K) (vanish : ∀ j, IsUnit j → fourier z b j = 0)
    (x : ZMod n) :
    ∑ A ∈ n.primeFactors.powerset, b (x + ∑ p ∈ A, step x p) = 0 := by
  apply filter_cube hz hn
  intro j
  by_cases hj : IsUnit j
  · exact Or.inl (vanish j hj)
  obtain ⟨p,hp,m,hm⟩ := nonunit_prime hj
  right
  refine ⟨p,hp,?_⟩
  calc
    j * step x p = ((j.val : ℕ) : ZMod n) * step x p := by rw [ZMod.natCast_zmod_val]
    _ = 0 := by rw [hm, Nat.cast_mul, mul_right_comm, step_order x hp, zero_mul]

/- Off the chosen prime, the steps are invisible. -/
omit [NeZero n] in
theorem off_coordinate {p q : ℕ} (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (ne : q ≠ p) (x : ZMod n) :
    ZMod.castHom (Nat.mem_primeFactors.mp hp).2.1 (ZMod p) (step x q) = 0 := by
  have pp := (Nat.mem_primeFactors.mp hp).1
  letI : Fact p.Prime := ⟨pp⟩
  have nq : (q : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,
      Nat.prime_dvd_prime_iff_eq pp (Nat.mem_primeFactors.mp hq).1]
    exact Ne.symm ne
  have eq := congrArg (ZMod.castHom (Nat.mem_primeFactors.mp hp).2.1 (ZMod p))
    (step_order x hq)
  rw [map_mul,map_natCast,map_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left nq

/- Exact residue at the chosen prime. -/
omit [NeZero n] in
theorem on_coordinate {p : ℕ} (hp : p ∈ n.primeFactors) (x : ZMod n) :
    ZMod.castHom (Nat.mem_primeFactors.mp hp).2.1 (ZMod p) (step x p) =
    if p^2 ∣ n then 0 else -ZMod.castHom (Nat.mem_primeFactors.mp hp).2.1 (ZMod p) x := by
  have hp' := Nat.mem_primeFactors.mp hp
  letI : Fact p.Prime := ⟨hp'.1⟩
  have eq : (↑(n/p) : ZMod p) = 0 ↔ p^2 ∣ n := by
    rw [ZMod.natCast_eq_zero_iff,Nat.dvd_div_iff_mul_dvd hp'.2.1,pow_two]
  unfold step
  split
  · next h => rw [map_natCast]; exact eq.mpr h
  · next h =>
    rw [map_mul,map_neg,map_pow,map_natCast,ZMod.pow_card_sub_one_eq_one (mt eq.mp h),mul_one]

/-- A corner survives precisely when no singleton-prime shift was used. -/
theorem corner_unit {x : ZMod n} (hx : IsUnit x)
    {A : Finset ℕ} (hA : A ⊆ n.primeFactors) :
    IsUnit (x + ∑ p ∈ A, step x p) ↔ A ⊆ repeated n := by
  constructor
  · intro unit p hp
    have hp' := hA hp
    letI : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp').1⟩
    refine mem_filter.mpr ⟨hp',?_⟩
    by_contra sing
    let f := ZMod.castHom (Nat.mem_primeFactors.mp hp').2.1 (ZMod p)
    have eq : f (x + ∑ q ∈ A, step x q) = 0 := by
      rw [map_add,map_sum,sum_eq_single_of_mem p hp]
      · rw [show f (step x p) = -f x from (on_coordinate hp' x).trans (if_neg sing),
          add_neg_cancel]
      · intro q hq ne
        exact off_coordinate hp' (hA hq) ne x
    exact (unit.map f).ne_zero eq
  · intro sub
    by_contra bad
    obtain ⟨p,hp,div⟩ := nonunit_prime bad
    letI : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
    let f := ZMod.castHom (Nat.mem_primeFactors.mp hp).2.1 (ZMod p)
    have eq : f (x + ∑ q ∈ A, step x q) = 0 := by
      have e := (ZMod.natCast_eq_zero_iff _ p).mpr div
      simpa only [← map_natCast f, ZMod.natCast_zmod_val] using e
    have h : ∀ q ∈ A, f (step x q) = 0 := by
      intro q hq
      by_cases hqp : q = p
      · subst q
        exact (on_coordinate hp x).trans (if_pos (mem_filter.mp (sub hq)).2)
      · exact off_coordinate hp (hA hq) hqp x
    rw [map_add,map_sum,sum_eq_zero h,add_zero] at eq
    exact (hx.map f).ne_zero eq

/-- The resulting convolution uses the same offsets at every unit. -/
theorem repeated_cube (hz : IsPrimitiveRoot z n) (hn : ¬ 2 ∣ n)
    (b : ZMod n → K) (vanish : ∀ j, IsUnit j → fourier z b j = 0)
    (support : ∀ i, ¬ IsUnit i → b i = 0) {x : ZMod n} (hx : IsUnit x) :
    ∑ A ∈ (repeated n).powerset, b (x + ∑ p ∈ A, (↑(n/p) : ZMod n)) = 0 := by
  have incl : repeated n ⊆ n.primeFactors := filter_subset _ _
  refine Eq.trans ?_ (prime_cube hz hn b vanish x)
  refine Eq.trans ?_ (sum_subset (f := fun A => b (x + ∑ p ∈ A, step x p))
    (powerset_mono.mpr incl) ?_)
  · apply sum_congr rfl
    intro A hA
    congr 2
    apply sum_congr rfl
    intro p hp
    rw [step, if_pos (mem_filter.mp (mem_powerset.mp hA hp)).2]
  · intro A hA bad
    apply support
    rw [corner_unit hx (mem_powerset.mp hA)]
    exact mt mem_powerset.mpr bad

/-- Equation (6), with F playing the role of B₀. The hypotheses specify
the values on both the unit and nonunit parts of the cyclic group. -/
theorem rational_filter (hz : IsPrimitiveRoot z n) (hn : ¬ 2 ∣ n)
    (F : K → K) (b : ZMod n → K)
    (value : ∀ y, IsUnit y → b y = F (ch z y))
    (support : ∀ y, ¬ IsUnit y → b y = 0)
    (vanish : ∀ j, IsUnit j → fourier z b j = 0) {x : ZMod n} (hx : IsUnit x) :
    ∑ A ∈ (repeated n).powerset, F (z^x.val * ∏ p ∈ A, z^(n/p)) = 0 := by
  refine Eq.trans ?_ (repeated_cube hz hn b vanish support hx)
  apply sum_congr rfl
  intro A hA
  have sub := mem_powerset.mp hA
  have incl : repeated n ⊆ n.primeFactors := filter_subset _ _
  have h := (corner_unit hx (sub.trans incl)).mpr sub
  have eq : ∑ p ∈ A, step x p = ∑ p ∈ A, (↑(n/p) : ZMod n) := by
    apply sum_congr rfl
    intro p hp
    rw [step, if_pos (mem_filter.mp (sub hp)).2]
  rw [eq] at h
  rw [value _ h,ch_add hz,ch_sum hz]
  congr 2
  apply prod_congr rfl
  intro p hp
  have lt := Nat.div_lt_self (NeZero.pos n) (Nat.mem_primeFactors.mp (incl (sub hp))).1.one_lt
  rw [ch, ZMod.val_cast_of_lt lt]

/-- Start with constant Fourier coefficients at all unit frequencies.
Subtracting the scaled input kills that constant. The same steps work for
any unit multiplier, and the application below takes it to be two. -/
theorem constant_filter (hz : IsPrimitiveRoot z n) (hn : ¬ 2 ∣ n)
    (R : K → K) (b : ZMod n → K)
    (value : ∀ y, IsUnit y → b y = R (ch z y))
    (support : ∀ y, ¬ IsUnit y → b y = 0)
    (constant : ∀ j k, IsUnit j → IsUnit k → fourier z b j = fourier z b k)
    {x : ZMod n} (hx : IsUnit x) :
    ∑ A ∈ (repeated n).powerset,
      (let t := z^x.val * ∏ p ∈ A, z^(n/p); R t + R (t^2)) = 0 := by
  have hu : IsUnit (2 : ZMod n) := by
    simpa only [Nat.cast_ofNat] using
      (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr hn)
  let c := fun y => b y + b (2*y)
  refine rational_filter hz hn (fun t => R t + R (t^2)) c ?_ ?_ ?_ hx
  · intro y hy
    unfold c
    rw [value y hy, value _ (hu.mul hy), two_mul, ch_add hz, ← pow_two]
  · intro y hy
    have bad : ¬IsUnit (2*y) := fun h => hy (isUnit_of_mul_isUnit_right h)
    simp only [c,support y hy,support _ bad,add_zero]
  · intro j hj
    let k := j * (↑(hu.unit⁻¹) : ZMod n)
    have hk : IsUnit k := hj.mul (Units.isUnit _)
    have eq : ∑ y, b (2*y) * ch z (j*y) = fourier z b k := by
      unfold fourier
      apply Fintype.sum_equiv hu.unit.mulLeft
      intro y
      change b (2*y) * ch z (j*y) = b (2*y) * ch z (k*(2*y))
      have inv : (↑(hu.unit⁻¹) : ZMod n) * 2 = 1 := hu.unit.inv_mul
      rw [show k*(2*y) = j*y by unfold k; rw [← mul_assoc, mul_assoc j, inv, mul_one]]
    change (∑ y, (b y + b (2*y)) * ch z (j*y)) = 0
    simp only [add_mul,sum_add_distrib]
    rw [eq,← constant j k hj hk]
    exact CharTwo.add_self_eq_zero _

#print axioms orthogonality
#print axioms inversion
#print axioms filter_cube
#print axioms prime_cube
#print axioms corner_unit
#print axioms repeated_cube
#print axioms rational_filter
#print axioms constant_filter

end FirstPrimes.FourierFilter
