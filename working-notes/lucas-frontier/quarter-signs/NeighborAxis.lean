import SquarefreeFrontier
namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m l q p w : ℕ} {s : List ℕ}

lemma hitsNeighbor (pr : Nat.Prime r) (odd : 2 < r)
    (un : ¬(r:ℤ) ∣ P^2-4*Q) (unit : ¬(r:ℤ) ∣ Q) :
    (r:ℤ) ∣ U P Q (r-1) ∨ (r:ℤ) ∣ U P Q (r+1) := by
  let _ : Fact (Nat.Prime r) := ⟨pr⟩
  let F := AlgebraicClosure (ZMod r)
  have inj : Function.Injective (algebraMap (ZMod r) F) := (algebraMap (ZMod r) F).injective
  have zero (z : ℤ) : (z:F) = 0 ↔ (r:ℤ) ∣ z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← inj.eq_iff, map_intCast, map_zero]
  have fr (z : ℤ) : (z:F)^r = z := by
    simpa only [map_pow,map_intCast] using congrArg (algebraMap (ZMod r) F)
      (ZMod.pow_card (z:ZMod r))
  have two : (2:F) ≠ 0 := by
    have h : ¬(r:ℤ) ∣ (2:ℤ) := by
      intro h
      have d : r ∣ 2 := by simpa using cast_dvd.mpr h
      exact odd.not_ge (Nat.le_of_dvd (by decide) d)
    simpa using mt (zero 2).mp h
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((P:F)^2-4*Q) (by decide : 0 < 2)
  let a := ((P:F)+z)/2
  let b := ((P:F)-z)/2
  have sum : (P:F) = a+b := by
    unfold a b
    rw [← add_div, eq_div_iff two]
    ring
  have mul : (Q:F) = a*b := by
    unfold a b
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero two two)]
    linear_combination hz
  have ne : a-b ≠ 0 := by
    intro e
    apply un
    rw [← zero]
    rw [Int.cast_sub,Int.cast_mul,Int.cast_pow]
    rw [sum,mul,sub_eq_zero.mp e]
    ring
  have hit (j) (eq : a^j = b^j) : (r:ℤ) ∣ U P Q j := by
    rw [← zero]
    have h : (a-b)*(U P Q j:F) = a^j-b^j := LucasContact.binet a b sum mul j
    rw [eq, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left ne
  have s : a^r+b^r = a+b := by rw [← add_pow_char, ← sum, fr]
  have p : a^r*b^r = a*b := by rw [← mul_pow, ← mul, fr]
  have pair : (a^r-a)*(a^r-b) = 0 := by linear_combination a^r*s - p
  rcases mul_eq_zero.mp pair with h|h
  · have x := sub_eq_zero.mp h
    have y : b^r = b := by rw [x] at s; exact add_left_cancel s
    have qn := mt (zero Q).mp unit
    have ab := mul_ne_zero_iff.mp (mul ▸ qn : a*b ≠ 0)
    left
    apply hit
    have one (c : F) (nc : c ≠ 0) (e : c^r = c) : c^(r-1) = 1 := by
      apply mul_right_cancel₀ nc
      rw [← pow_succ, Nat.sub_add_cancel (by omega), e, one_mul]
    rw [one _ ab.1 x, one _ ab.2 y]
  · have x := sub_eq_zero.mp h
    have y : b^r = a := by rw [x,add_comm a b] at s; exact add_left_cancel s
    right
    apply hit
    rw [pow_succ,pow_succ,x,y,mul_comm]


theorem axisUnit (hp : Admissible P Q) (pr : Nat.Prime l) (odd : 2 < l)
    (qr : Nat.Prime q) (big : l+1 < q) : (U P Q q:ZMod l) ≠ 0 := by
  rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  by_cases d : (l:ℤ) ∣ P^2-4*Q
  · have eq := (Nat.prime_dvd_prime_iff_eq pr qr).mp
      ((LucasDiscriminant.ramified (Nat.prime_def.mp pr) (admissibleCp hp) d q).mp h)
    omega
  obtain ⟨k,pk,_,law⟩ := firstLaw (Nat.prime_def.mp pr) d qr.pos h
  rcases (Nat.dvd_prime qr).mp ((law q).mp h) with e|e
  · have f := (law 1).mpr (by rw [e])
    have : l ∣ 1 := by simpa [U] using cast_dvd.mpr f
    exact (by omega : l ≠ 1) (Nat.eq_one_of_dvd_one this)
  · subst k
    rcases rankNeighbor qr.pos pr odd d law with a|a
    · have := Nat.le_of_dvd (by omega) a; omega
    · have := Nat.le_of_dvd (by omega) a; omega

lemma cassiniShift (P Q : ℤ) (j : ℕ) :
    U P Q (j+1)^2 - U P Q j * U P Q (j+2) = Q^j := by
  induction j with
  | zero => simp [U]
  | succ j ih =>
    rw [pow_succ Q,← ih,recU (j+1),recU j]
    ring

lemma oddScale {A B : ℤ} (c : ZMod l)
    (a : (A:ZMod l)^2 = (P:ZMod l)^2*c)
    (b : (B:ZMod l) = (Q:ZMod l)*c) (j : ℕ) :
    (U A B (2*j+1):ZMod l) = (U P Q (2*j+1):ZMod l)*c^j := by
  match j with
  | 0 => simp [U]
  | 1 => simp [U,a,b,← sq]; ring
  | j+2 =>
    rw [show 2*(j+2)+1=2*j+1+4 by omega,oddStep,oddStep P Q,
      show 2*j+1+2=2*(j+1)+1 by omega,oddScale c a b (j+1),oddScale c a b j,a,b]
    ring

#print axioms axisUnit
#print axioms oddScale
end Granville
