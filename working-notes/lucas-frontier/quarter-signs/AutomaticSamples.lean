import OrbitDescent
import Mathlib.Data.Fintype.Pigeonhole

namespace Granville.AutomaticSamples

variable {A U V B : Type*} [AddCommGroup A] [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup B]

/-- A is the group of integral Picard classes, U their reductions and
    V the leading vectors of formal points. lead sends X to the leading
    vector of [2]X. -/
theorem double_surjective [Fintype U] [Fintype V] (red : A →+ U) (lead : A →+ V)
    (onto : Function.Surjective red) (size : Fintype.card U = Fintype.card V)
    (unique : Function.Injective fun x : A => x+x)
    (deep : ∀ x, lead x = 0 → ∃ z, red z = 0 ∧ x+x=z+z) :
    Function.Surjective lead := by
  choose lift section_eq using onto
  have inj : Function.Injective (fun u => lead (lift u)) := by
    intro u v eq
    change lead (lift u) = lead (lift v) at eq
    obtain ⟨z, hz, same⟩ := deep (lift u-lift v) (by rw [map_sub, eq, sub_self])
    have diff : lift u-lift v=z := unique same
    rw [← diff, map_sub, section_eq, section_eq] at hz
    exact sub_eq_zero.mp hz
  have sur : Function.Surjective (fun u => lead (lift u)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, size⟩ |>.2
  exact fun v => by
    obtain ⟨u,hu⟩ := sur v
    exact ⟨lift u,hu⟩

/-- Without torsion-freeness, the kernel of the induced map on reductions is
    exactly the reduction of the integral 2-torsion. -/
theorem double_kernel (red : A →+ U) (lead : A →+ V)
    (deep : ∀ x, lead x = 0 ↔ ∃ z, red z = 0 ∧ x+x=z+z)
    (x : A) :
    lead x = 0 ↔ ∃ t, t+t=0 ∧ red t=red x := by
  rw [deep]
  constructor
  · rintro ⟨z,hz,eq⟩
    exact ⟨x-z,by rw [sub_add_sub_comm,eq,sub_self],by rw [map_sub,hz,sub_zero]⟩
  · rintro ⟨t,ht,eq⟩
    exact ⟨x-t,by rw [map_sub,eq,sub_self],by rw [sub_add_sub_comm,ht,sub_zero]⟩

/-- Every formal point has an integral half once all leading vectors
    are obtained. Match means agreement modulo the second neighborhood. -/
theorem formal_half (F : AddSubgroup A) (lead : A →+ V)
    (onto : Function.Surjective lead) (tangent : A → V)
    (match_lead : ∀ x ∈ F, ∀ y, lead y = tangent x →
      ∃ z ∈ F, x-(y+y)=z+z) :
    ∀ x ∈ F, ∃ b, b+b=x := by
  intro x hx
  obtain ⟨y,eq⟩ := onto (tangent x)
  obtain ⟨z,_,h⟩ := match_lead x hx y eq
  exact ⟨z+y, by rw [add_add_add_comm,← h,sub_add_cancel]⟩

/-- A character constant on equal-degree differences cannot
    obstruct the span if all leading vectors occur. -/
theorem no_character {D : Type*} (lead : A →+ V) (onto : Function.Surjective lead)
    (weight : D → ℕ) (value : D → V)
    (move : ∀ x, ∃ a b, weight a = weight b ∧ lead x = value a - value b)
    (l : V →+ B) (bit : B)
    (same : ∀ x, l (value x) = weight x • bit) :
    ∀ v, l v = 0 := by
  intro v
  obtain ⟨x,rfl⟩ := onto v
  obtain ⟨a,b,h,eq⟩ := move x
  rw [eq,map_sub,same,same,h,sub_self]

/-- The quadratic Hasse-Weil bound forbids a constant trace on the
    smooth sample locus. The excluded locus has at most 3g+3 points. -/
theorem trace_bound (g Q N : ℤ) (hg : 1 ≤ g) (hQ : (4*g+1)^2 ≤ Q)
    (split : 2*(Q-3*g-2) ≤ N)
    (weil : (N-Q-1)^2 ≤ (4*g-2)^2*Q) : False := by
  let u := 4*g+1
  let c := 6*g+5
  let a := 4*g-2
  have h1 : 0 < u^2-c-a*u := by dsimp [u,c,a]; nlinarith
  have h2 : 0 < u^2-c+a*u := by dsimp [u,c,a]; nlinarith
  have h3 : 0 < 2*u^2-2*c-a^2 := by dsimp [u,c,a]; nlinarith
  have h4 : 0 ≤ Q-u^2 := by dsimp [u]; linarith
  have bad : 0 < (Q-c)^2-a^2*Q := by
    rw [show (Q-c)^2-a^2*Q =
      (Q-u^2)^2 + (2*u^2-2*c-a^2)*(Q-u^2) + (u^2-c-a*u)*(u^2-c+a*u) by ring]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (sq_nonneg _) (mul_nonneg h3.le h4)) (mul_pos h1 h2)
  have low : 0 ≤ Q-c := by dsimp [c]; nlinarith
  have high : Q-c ≤ N-Q-1 := by dsimp [c]; linarith
  change (N-Q-1)^2 ≤ a^2*Q at weil
  nlinarith [mul_nonneg (sub_nonneg.mpr high) (add_nonneg low (low.trans high))]

private theorem two_pow_large (v : ℕ) : v+1 ≤ 2^v := by
  induction v with
  | zero => simp
  | succ v ih => rw [pow_succ]; omega

private theorem two_pow_strict (v : ℕ) (hv : 2 ≤ v) : v+1 < 2^v := by
  induction v with
  | zero => omega
  | succ v ih =>
    rw [pow_succ]
    have h := two_pow_large v
    omega

/-- The extra bit in the positive-degree inverse square root coefficients
    handles the term of degree three even at m=3. Here v is the two-adic
    valuation of the integration denominator. -/
theorem last_term (l m v : ℕ) (hl : 2 ≤ l) (hm : 3 ≤ m)
    (hv : 2^v ≤ l+1) : v+3 ≤ 2+l*(m-2) := by
  have lo := Nat.mul_le_mul_left l (show 1 ≤ m-2 by omega)
  rw [Nat.mul_one] at lo
  by_cases h : 2 ≤ v
  · have := two_pow_strict v h
    omega
  · omega

theorem other_terms (j l m v : ℕ) (hj : 1 ≤ j) (hm : 3 ≤ m)
    (hv : 2^v ≤ j+l+1) : v+3 ≤ 1+j*m+l*(m-2) := by
  have h := two_pow_large v
  have a := Nat.mul_le_mul_left j hm
  have b := Nat.mul_le_mul_left l (show 1 ≤ m-2 by omega)
  rw [Nat.mul_one] at b
  omega

theorem higher_powers (i v : ℕ) (hi : 2 ≤ i) (hv : 2^v ≤ 2*i+1) :
    v+3 ≤ 2*i+1 := by
  by_cases h : 3 ≤ v
  · have h' : v+2 < 2^v := by
      cases v with
      | zero => omega
      | succ v =>
        rw [pow_succ]
        have := two_pow_strict v (by omega)
        omega
    omega
  · omega

#print axioms last_term
#print axioms other_terms
#print axioms higher_powers
#print axioms double_surjective
#print axioms double_kernel
#print axioms formal_half
#print axioms no_character
#print axioms trace_bound
end Granville.AutomaticSamples
