import FirstPrimes.BinaryPeriod

namespace FirstPrimes.FiberCorrelation
open FirstPrimes.BinaryPeriod Finset MonoidAlgebra

variable {G : Type} [CommGroup G]

local instance : CharP (MonoidAlgebra F G) 2 where
  cast_eq_zero_iff k := by
    let f : F →+* MonoidAlgebra F G := singleOneRingHom
    rw [← map_natCast f,← map_zero f,f.injective.eq_iff]
    exact ZMod.natCast_eq_zero_iff k 2

noncomputable def push (s : Finset G) (d : ℕ) (f : G → F) : MonoidAlgebra F G :=
  ∑ x ∈ s, single (x^d) (f x)

/-- The summation set represents the sign classes. -/
def Stable (s : Finset G) (d : ℕ) (f : G → F) :=
  ∀ a : G, push s d (fun x => f (a*x)) = single ((a^d)⁻¹) 1 * push s d f

theorem add_sum {ι : Type} (t : Finset ι) (s : Finset G) (d : ℕ) (f : ι → G → F) :
    push s d (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, push s d (f i) := by
  unfold push
  rw [sum_comm (s:=t)]
  apply sum_congr rfl
  intro x _
  exact map_sum (singleAddHom (x^d)) (fun i => f i x) t

theorem power (s : Finset G) (d j : ℕ) (inv : ∀ x : G, (x^d)^(2^j) = (x^d)⁻¹)
    (f : G → F) :
    (push s d f)^(2^j) = ∑ x ∈ s, single ((x^d)⁻¹) (f x) := by
  have bits (y : F) (k : ℕ) : y^(2^k)=y := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
  rw [push,← iterateFrobenius_def,map_sum]
  simp only [iterateFrobenius_def,single_pow,inv,bits]

theorem cross (s : Finset G) (d j : ℕ) (inv : ∀ x : G, (x^d)^(2^j) = (x^d)⁻¹)
    (f g : G → F) (st : Stable s d g) (eq : ∀ a : G, ∑ x ∈ s, f x * g (a*x) = 0) :
    (push s d f)^(2^j)*push s d g = 0 := by
  have z : push s d (fun a => ∑ x ∈ s, f x * g (a*x)) = 0 := by simp [eq,push]
  rw [add_sum s s d (fun x a => f x * g (a*x))] at z
  rw [power s d j inv,sum_mul,← z]
  apply sum_congr rfl
  intro x _
  calc
    _ = single 1 (f x) * (single ((x^d)⁻¹) 1 * push s d g) := by
      rw [← mul_assoc,single_mul_single,mul_one,one_mul]
    _ = _ := by
      rw [← st x,push,mul_sum,push]
      apply sum_congr rfl
      intro a _
      rw [single_mul_single,one_mul,mul_comm x a]

theorem vanish {ι : Type} (s : Finset G) (d j : ℕ) (hj : 0<j)
    (inv : ∀ x : G, (x^d)^(2^j) = (x^d)⁻¹)
    (t : Finset ι) (a : ι → G) (f : G → F) (st : Stable s d f)
    (eq : ∀ y : G, ∑ i ∈ t, ∑ x ∈ s, f x * f (a i*y*x) = 0) :
    push s d (fun x => ∑ i ∈ t, f (a i*x)) = 0 := by
  let g (x : G) := ∑ i ∈ t, f (a i*x)
  have lin (y : G) : push s d (fun x => g (y*x)) =
      (∑ i ∈ t, single (((a i*y)^d)⁻¹) (1:F)) * push s d f := by
    unfold g
    simp_rw [← mul_assoc]
    rw [add_sum t s d (fun i x => f (a i*y*x)),sum_mul]
    exact sum_congr rfl fun i _ => st _
  have fac : push s d g = (∑ i ∈ t, single ((a i^d)⁻¹) (1:F)) * push s d f := by
    simpa only [one_mul,mul_one] using lin 1
  have sg : Stable s d g := by
    intro y
    rw [lin,fac,← mul_assoc,mul_sum]
    simp only [mul_pow,mul_inv_rev,single_mul_single,one_mul]
  have z := cross s d j inv f g sg (by
    intro y
    unfold g
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    exact eq y)
  let Y := push s d g
  have nil : Y^(2^j+1) = 0 := by
    rw [pow_succ]
    unfold Y
    conv_lhs => lhs;rw [fac,mul_pow]
    rw [mul_assoc,z,mul_zero]
  have fixed : (Y^(2^j))^(2^j) = Y := by
    unfold Y
    rw [power s d j inv,← iterateFrobenius_def,map_sum]
    have u (x : F) (k : ℕ) : x^(2^k) = x := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
    simp only [iterateFrobenius_def,single_pow,inv_pow,inv,inv_inv,u,push]
  change Y = 0
  rw [← fixed,← pow_mul]
  exact pow_eq_zero_of_le (by have := Nat.le_pow (a:=2) hj;nlinarith) nil

section Signs
variable [DecidableEq G] [HasDistribNeg G] {s : Finset G} {d : ℕ}

theorem translate {M : Type} [AddCommMonoid M] (hs : ∀ x, -x ∈ s ↔ x ∉ s)
    (f : G → M) (sym : ∀ x, f (-x) = f x) (a : G) :
    ∑ x ∈ s, f (a*x) = ∑ x ∈ s, f x := by
  let r (x : G) := if x ∈ s then x else -x
  have mem (x) : r x ∈ s := by unfold r;split;assumption;exact (hs _).mpr (by assumption)
  have back (a x : G) (h : x ∈ s) : r (a⁻¹*r (a*x)) = x := by
    by_cases e : a*x ∈ s
    · simp [r,e,h]
    · have he : -x ∉ s := by simp [hs,h]
      simp [r,e,he]
  refine sum_bij' (fun x _ => r (a*x)) (fun x _ => r (a⁻¹*x))
    (fun _ _ => mem _) (fun _ _ => mem _) (fun x hx => back a x hx)
    (fun x hx => by simpa only [inv_inv] using back a⁻¹ x hx) ?_
  intro x _
  by_cases b : a*x ∈ s <;> simp [r,b,sym]

theorem stable (hs : ∀ x, -x ∈ s ↔ x ∉ s) (hd : Even d) (f : G → F)
    (sym : ∀ x, f (-x) = f x) : Stable s d f := by
  intro a
  have h := translate hs (fun x => single (x^d) (f x)) (by simp [hd.neg_pow,sym]) a
  unfold push
  rw [← h,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [single_mul_single,mul_pow,inv_mul_cancel_left,one_mul]

theorem fibers (hs : ∀ x, -x ∈ s ↔ x ∉ s) (hd : Even d) (f : G → F)
    (sym : ∀ x, f (-x) = f x) (z : push s d f = 0) (a : G) :
    ∑ x ∈ s with x^d = 1, f (a*x) = 0 := by
  have e := stable hs hd f sym a
  rw [z,mul_zero,push] at e
  have y := congrArg (fun u : MonoidAlgebra F G => u 1) e
  change (∑ x ∈ s, (single (x^d) (f (a*x)):G →₀ F)) 1 = 0 at y
  rw [Finsupp.finset_sum_apply] at y
  simpa only [sum_filter,MonoidAlgebra.single_apply] using y
end Signs

end FirstPrimes.FiberCorrelation
