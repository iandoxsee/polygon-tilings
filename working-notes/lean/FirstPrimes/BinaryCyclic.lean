import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic

/-! An exact polynomial test for simultaneous binary differences on a cycle.
A right shift by a acts by multiplication by X^a. -/
noncomputable section
namespace FirstPrimes.BinaryCyclic
open Polynomial AdjoinRoot Finset
abbrev F := ZMod 2

def modulus (n : ℕ) : F[X] := X^n - C 1
variable {n : ℕ} [NeZero n]

def encode (f : ZMod n → F) : F[X] :=
  ∑ x : ZMod n, C (f x) * X^x.val

def imageOf (f : ZMod n → F) := mk (modulus n) (encode f)

theorem read_back (f : ZMod n → F) (x : ZMod n) :
    (encode f).coeff x.val = f x := by
  unfold encode
  rw [Polynomial.finset_sum_coeff,Finset.sum_eq_single x]
  · simp
  · intro y _ h
    rw [coeff_C_mul_X_pow,if_neg (fun e => h ((ZMod.val_injective n) e.symm))]
  · simp

theorem inject_zero (f : ZMod n → F) : imageOf f = 0 ↔ f = 0 := by
  constructor
  · intro h
    by_contra ne
    have nz : encode f ≠ 0 := by
      intro z
      apply ne
      funext x
      rw [←read_back f x,z,coeff_zero]
      rfl
    refine mk_ne_zero_of_natDegree_lt (monic_X_pow_sub_C 1 (NeZero.ne n)) nz ?_ h
    rw [natDegree_X_pow_sub_C]
    refine Nat.lt_of_le_of_lt ?_ (Nat.sub_lt (NeZero.pos n) (by decide : 0 < 1))
    apply natDegree_sum_le_of_forall_le
    intro i _
    have hi := i.val_lt
    have q := natDegree_mul_le (p:=C (f i)) (q:=(X : F[X])^i.val)
    rw [natDegree_C,natDegree_X_pow] at q
    exact q.trans (by omega)
  · rintro rfl
    simp [imageOf,encode]

theorem root_add (a b : ZMod n) :
    root (modulus n) ^ (a+b).val = root (modulus n)^a.val * root (modulus n)^b.val := by
  have h := mk_self (f:=modulus n)
  unfold modulus at h
  rw [map_sub,map_pow,mk_X,map_one,sub_eq_zero] at h
  change root (modulus n)^n = 1 at h
  rw [ZMod.val_add,←pow_add]
  exact (show ∀ j : ℕ, root (modulus n)^(j%n) = root (modulus n)^j by
    intro j
    nth_rw 2 [←Nat.mod_add_div j n]
    rw [pow_add,pow_mul,h,one_pow,mul_one]) _

theorem shift (f : ZMod n → F) (a : ZMod n) :
    imageOf (fun x => f (x-a)) = root (modulus n)^a.val * imageOf f := by
  unfold imageOf encode
  rw [map_sum,map_sum,Finset.mul_sum,←Equiv.sum_comp (Equiv.addRight a)]
  refine sum_congr rfl ?_
  intro i _
  change mk (modulus n) (C (f ((i+a)-a)) * X^(i+a).val) = _
  rw [add_sub_cancel_right,map_mul,map_pow,mk_X,root_add,map_mul,map_pow,mk_X]
  ring

theorem add (f g : ZMod n → F) :
    imageOf (fun x => f x + g x) = imageOf f + imageOf g := by
  simp only [imageOf,encode,map_add,add_mul,Finset.sum_add_distrib]

def act : List (ZMod n) → (ZMod n → F) → ZMod n → F
  | [], f => f
  | a::as, f => fun x => act as f x + act as f (x-a)

def factors (as : List (ZMod n)) : F[X] :=
  (as.map fun a => 1 + (X : F[X])^a.val).prod

theorem product (as : List (ZMod n)) (f : ZMod n → F) :
    imageOf (act as f) = mk (modulus n) (factors as * encode f) := by
  induction as with
  | nil => simp [act,imageOf,factors]
  | cons a as ih =>
    rw [act,add,shift,ih]
    have h : factors (a::as) = (1+(X:F[X])^a.val) * factors as := by simp [factors]
    rw [h,mul_assoc,map_mul _ (1 + X^a.val),map_add,map_one,map_pow,mk_X,add_mul,one_mul]


open EuclideanDomain in
theorem divide_out (d b a : F[X]) (nd : d ≠ 0) :
    d ∣ a*b ↔ (d / EuclideanDomain.gcd d b) ∣ a := by
  let c := EuclideanDomain.gcd d b
  have cd : c ∣ d := EuclideanDomain.gcd_dvd_left _ _
  have cb : c ∣ b := EuclideanDomain.gcd_dvd_right _ _
  have nc : c ≠ 0 := by
    intro h
    exact nd (zero_dvd_iff.mp (h ▸ cd))
  change _ ↔ d/c ∣ a
  rw [← mul_dvd_mul_iff_left (b:=d/c) nc,EuclideanDomain.mul_div_cancel' nc cd,mul_comm c a]
  constructor
  · intro h
    unfold c
    rw [EuclideanDomain.gcd_eq_gcd_ab,mul_add,←mul_assoc,←mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_left h _)
  · intro h
    exact dvd_trans h (mul_dvd_mul_left _ cb)

def annihilator (f : ZMod n → F) : F[X] :=
  modulus n / EuclideanDomain.gcd (modulus n) (encode f)

/-- A product of cyclic differences vanishes exactly when the gcd-reduced
modulus divides the product of the binomials. No separability assumption. -/
theorem exact_test (as : List (ZMod n)) (f : ZMod n → F) :
    act as f = 0 ↔ annihilator f ∣ factors as := by
  rw [← inject_zero,product,mk_eq_zero]
  exact divide_out _ _ _ (X_pow_sub_C_ne_zero (NeZero.pos n) 1)

def convolution (f g : ZMod n → F) (x : ZMod n) : F :=
  ∑ i : ZMod n, f i * g (x-i)

theorem convolution_product (f g : ZMod n → F) :
    imageOf (convolution f g) = imageOf f * imageOf g := by
  have h : imageOf f = ∑ i, mk (modulus n) (C (f i)) * root (modulus n)^i.val := by
    simp only [imageOf,encode,map_sum,map_mul,map_pow,mk_X]
  rw [h,Finset.sum_mul]
  unfold convolution
  change mk (modulus n) (∑ x, C (∑ i, f i * g (x-i)) * X^x.val) = _
  simp only [map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,←shift]
  simp only [imageOf,encode,map_sum,map_mul,mul_assoc,Finset.mul_sum]


def correlation (mask signal : ZMod n → F) (x : ZMod n) : F :=
  ∑ i : ZMod n, mask i * signal (x+i)

def reversed (mask : ZMod n → F) (x : ZMod n) : F := mask (-x)

theorem convolution_eq (mask signal : ZMod n → F) :
    correlation mask signal = convolution (reversed mask) signal := by
  funext x
  unfold correlation convolution reversed
  rw [← Equiv.sum_comp (Equiv.neg (ZMod n)) (fun i => mask (-i) * signal (x-i))]
  simp

theorem convolution_test (as : List (ZMod n)) (f g : ZMod n → F) :
    act as (convolution f g) = 0 ↔
    (modulus n / EuclideanDomain.gcd (modulus n) (encode f * encode g)) ∣ factors as := by
  rw [← inject_zero,product,map_mul]
  change mk (modulus n) (factors as) * imageOf (convolution f g) = 0 ↔ _
  rw [convolution_product]
  unfold imageOf
  rw [←map_mul,←map_mul,mk_eq_zero]
  exact divide_out _ _ _ (X_pow_sub_C_ne_zero (NeZero.pos n) 1)

/-- Reverse the mask before multiplying the two polynomials. A choice of
orientation is fixed by using x-a for a single cyclic shift. -/
theorem correlation_test (as : List (ZMod n)) (mask signal : ZMod n → F) :
    act as (correlation mask signal) = 0 ↔
    (modulus n / EuclideanDomain.gcd (modulus n)
      (encode (reversed mask) * encode signal)) ∣ factors as := by
  rw [convolution_eq,convolution_test]

omit [NeZero n] in
theorem act_shift (as : List (ZMod n)) (a : ZMod n) (f : ZMod n → F) :
    act as (fun x => f (x+a)) = fun x => act as f (x+a) := by
  induction as with
  | nil => rfl
  | cons t as ih =>
    rw [act,ih]
    funext x
    simp only [act,sub_add_eq_add_sub]

omit [NeZero n] in
theorem act_add (as : List (ZMod n)) (f g : ZMod n → F) :
    act as (fun x => f x + g x) = fun x => act as f x + act as g x := by
  induction as with
  | nil => rfl
  | cons t as ih =>
    rw [act,ih]
    funext x
    rw [act,act]
    exact add_add_add_comm _ _ _ _

/-- Sums of translates of a single signal, including the length one sum. -/
def block (g : ZMod n → F) : ℕ → ZMod n → F
  | 0, _ => 0
  | r+1, x => block g r x + g (x+r)

theorem block_test (as : List (ZMod n)) (mask signal : ZMod n → F) :
    (∀ r, act as (correlation mask (block signal r)) = 0) ↔
    (modulus n / EuclideanDomain.gcd (modulus n)
      (encode (reversed mask) * encode signal)) ∣ factors as := by
  rw [←correlation_test]
  constructor
  · intro h
    simpa [block] using h 1
  · intro h r
    induction r with
    | zero =>
      have eq : correlation mask (block signal 0) = 0 := by
        funext x
        simp [correlation,block]
      rw [eq]
      clear h
      induction as with
      | nil => rfl
      | cons t as ih =>
        funext x
        simp [act,ih]
    | succ r ih =>
      have eq : correlation mask (block signal (r+1)) =
          fun x => correlation mask (block signal r) x + correlation mask signal (x+r) := by
        funext x
        simp only [correlation,block,mul_add,sum_add_distrib]
        congr 1
        apply sum_congr rfl
        intro i _
        rw [add_right_comm x i]
      rw [eq,act_add,act_shift,h,ih]
      simp
      rfl

end FirstPrimes.BinaryCyclic
