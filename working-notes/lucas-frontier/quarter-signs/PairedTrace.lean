import RecursiveNorm

namespace Granville.PairedTrace
open Finset

/-- If n independent observations vanish on k distinct elements
    then the ambient binary group has at least k * 2^n elements. -/
theorem capacity {A I X : Type*} [AddCommGroup A] [Fintype A] [Fintype X]
    [Fintype I] [DecidableEq I] (L : I → A →+ ZMod 2) (u : I → A)
    (delta : ∀ i j, L i (u j) = if i = j then 1 else 0)
    (v : X → A) (inj : Function.Injective v) (hz : ∀ i j, L i (v j) = 0) :
    Fintype.card X * 2 ^ Fintype.card I ≤ Fintype.card A := by
  let g := fun t : I → ZMod 2 => ∑ j, (t j).val • u j
  have h : ∀ (t : I → ZMod 2) i, L i (g t) = t i := by
    intro t i
    simp [g,map_sum,map_nsmul,delta,nsmul_eq_mul]
  let e : X × (I → ZMod 2) → A := fun a => v a.1 + g a.2
  have hi : Function.Injective e := by
    rintro ⟨a,t⟩ ⟨b,s⟩ eq
    change v a + g t = v b + g s at eq
    have same : t = s := by
      funext i
      have q := congrArg (L i) eq
      rwa [map_add,map_add,hz,hz,zero_add,zero_add,h,h] at q
    subst s
    have same' := inj (add_right_cancel eq)
    exact Prod.ext same' rfl
  simpa [Fintype.card_prod,Fintype.card_fun,ZMod.card] using
    Fintype.card_le_of_injective e hi

/-- Dimension bound with a radical of size at most four. -/
theorem small {A : Type*} [AddCommGroup A] [Finite A]
    (W K : AddSubgroup A) (orth : W ≤ K)
    (dual : Nat.card W ≤ 4 * Nat.card (A ⧸ K)) :
    Nat.card W ^ 2 ≤ 4 * Nat.card A := by
  have h := Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective orth)
  rw [K.card_eq_card_quotient_mul_card_addSubgroup,pow_two,← mul_assoc]
  exact Nat.mul_le_mul dual h

/-- First terminal entry for the two pairs x,x² and y,y². -/
theorem paired {R : Type*} [CommRing R] [CharP R 2] (tr : R →+ R)
    (sq : ∀ x, tr (x^2) = tr x) (x y : R) :
    tr ((x+x^2)*(y+y^2)) = tr (x*y^2+x^2*y) := by
  have two : (2:R)=0 := CharP.cast_eq_zero R 2
  rw [show (x+x^2)*(y+y^2) = x*y + (x*y)^2 + (x*y^2+x^2*y) by ring,
      map_add,map_add,sq,← two_mul,two,zero_mul,zero_add]

/-- The two infinity tests jointly force equality of the
    doubling-orbit sums for 1 and 3. -/
theorem twoChoices {R : Type*} [CommRing R]
    (a b c d : R) (three : a+c=0) (four : a+b+c+d=0)
    (third : a+d=0) : a=b := by
  linear_combination three + third - four

/-- If every quartet passing the sign test has zero first vector,
    at least r-1 labels fail the sign test. One extra coordinate
    records the two equal adjacent entries. -/
theorem failures {V I J L : Type*} [Fintype V] [Fintype I] [Fintype J]
    (size : Fintype.card V = 2 ^ Fintype.card I)
    (adj : V → ZMod 2) (bad : V → J → ZMod 2)
    (obs : V → L → ZMod 2)
    (separates : Function.Injective obs)
    (regenerate : ∀ x y, adj x = adj y → bad x = bad y → obs x = obs y) :
    Fintype.card I ≤ 1 + Fintype.card J := by
  classical
  have inj : Function.Injective (fun x => (adj x, bad x)) := by
    intro x y h
    exact separates (regenerate x y (congrArg Prod.fst h) (congrArg Prod.snd h))
  have h := Fintype.card_le_of_injective _ inj
  rw [size, Fintype.card_prod, Fintype.card_fun, ZMod.card] at h
  have k : 2 ^ Fintype.card I ≤ 2 ^ (1 + Fintype.card J) := by
    rw [pow_add]
    simpa only [pow_one] using h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp k

/-- Squaring the coefficient dual to the paired trace gives x^4+x.
    A nonzero mask at a single place cannot be invariant under the
    required translation if x and x+y are both outside the four roots. -/
theorem noFixed {K : Type*} [Field K] [CharP K 2]
    (x y m : K) (bit : m=0 ∨ m=1)
    (hx : x^4 ≠ x) (hd : (x+y)^4 ≠ x+y) :
    x^4+x ≠ m*(y^4+y) := by
  have two : (2:K)=0 := CharP.cast_eq_zero K 2
  intro h
  rcases bit with h0|h1
  · rw [h0,zero_mul] at h
    apply hx
    linear_combination h - x*two
  · rw [h1,one_mul] at h
    apply hd
    linear_combination h + (2*x^3*y+3*x^2*y^2+2*x*y^3-x+y^4)*two

/-- At the odd center the difference with the 3-translate is a
    rational function of degree at most four over the binary field. -/
theorem oddDifference {K : Type*} [Field K] [CharP K 2]
    (t : K) (a : 1+t ≠ 0) (b : 1+t^3+t ≠ 0) :
    ((1+t)⁻¹ + (1+t^3+t)⁻¹) * ((1+t)*(1+t^3+t)) = t^3 := by
  have two : (2:K)=0 := CharP.cast_eq_zero K 2
  rw [add_mul, ← mul_assoc,inv_mul_cancel₀ a,one_mul,
    mul_comm (1+t) (1+t^3+t),← mul_assoc,inv_mul_cancel₀ b,one_mul]
  linear_combination (1+t)*two

#print axioms failures
#print axioms noFixed
#print axioms oddDifference
#print axioms capacity
#print axioms small
#print axioms paired
#print axioms twoChoices
end Granville.PairedTrace
