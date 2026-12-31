import LatticeRoots

/-! Integral choices of the square roots in the four coefficient families.
The identities for the reduced digits hold in rings with nilpotents.
Ian Doxsee used Astra 6.3 extensively. -/
namespace LatticeRoots
open FirstPrimes FirstPrimes.LatticeRows

variable {A R : Type} [CommRing A] [CommRing R] {S t : A} {M D₀ e : ℕ}

theorem quarter (bar : A →+* A) {r : A} (sq : r^4 = -1) (iv : bar r*r=1) :
    (r^2)^2 = -1 ∧ bar (r^2)=-(r^2) ∧
    (r-r^3)^2=2 ∧ bar (r-r^3)=r-r^3 := by
  have u : IsUnit r := isUnit_of_dvd_one ⟨bar r,iv.symm.trans (mul_comm _ _)⟩
  have b₁ : bar r= -r^3 := by
    apply u.mul_left_inj.mp
    rw [iv,neg_mul,←pow_succ,sq,neg_neg]
  have b₂ : bar (r^2)= -r^2 := by
    apply (u.pow 2).mul_left_inj.mp
    rw [inverse_pow iv,neg_mul,←pow_add,sq,neg_neg]
  have b₃ : bar (r^3)= -r := by
    apply (u.pow 3).mul_left_inj.mp
    rw [inverse_pow iv,neg_mul,←pow_succ',sq,neg_neg]
  refine ⟨by rw [←pow_mul];exact sq, b₂,?_,?_⟩
  · linear_combination (r^2-2)*sq
  · rw [map_sub,b₁,b₃];ring

theorem third [IsDomain A] (bar : A →+* A) {ω : A}
    (hω : IsPrimitiveRoot ω 3) (iv : bar ω*ω=1) :
    (ω-bar ω)^2 = -3 ∧ bar (ω-bar ω) = -(ω-bar ω) ∧ ω+bar ω = -1 := by
  have u := hω.isUnit (by decide)
  have c : bar ω = ω^2 := by
    apply u.mul_left_inj.mp
    rw [iv,←pow_succ,hω.pow_eq_one]
  have d : bar (bar ω) = ω := by
    have b : IsUnit (bar ω) := u.map bar
    apply b.mul_left_inj.mp
    rw [←map_mul,iv,map_one,mul_comm,iv]
  have ex : ω+bar ω = -1 := by
    have f := hω.geom_sum_eq_zero (by decide)
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,pow_zero,pow_one] at f
    rw [c];linear_combination f
  refine ⟨?_,by rw [map_sub,d,neg_sub],ex⟩
  rw [show (ω-bar ω)^2=(ω+bar ω)^2-4*(bar ω*ω) by ring,ex,iv]
  ring

variable [IsDomain A] [CharP R 2]

/-- The odd part contributes either 1 or i(ω−ω⁻¹). -/
theorem odd_root (π : A →+* R) (bar : A →+* A) {i : A}
    (si : i^2= -1) (bi : bar i= -i) (ht : IsPrimitiveRoot t M) (it : bar t*t=1)
    (hd : D₀=1 ∨ D₀=3) (dd : D₀ ∣ M) (hm : 0<M) :
    ∃ c : A, c^2 = (D₀:A) ∧ bar c=c ∧ π c = (if decide (D₀=3) then π i else 1) := by
  rcases hd with rfl|rfl
  · exact ⟨1,by simp⟩
  let ω := t^(M/3)
  have hω : IsPrimitiveRoot ω 3 := ht.pow hm (Nat.div_mul_cancel dd).symm
  obtain ⟨d,b,v⟩ := third bar hω (inverse_pow it _)
  refine ⟨i*(ω-bar ω),?_,?_,?_⟩
  · rw [mul_pow,si,d];norm_num
  · rw [map_mul,bi,b,neg_mul_neg]
  · rw [map_mul,map_sub,CharTwo.sub_eq_add,←map_add,v,map_neg,map_one,
      CharTwo.neg_eq,mul_one]
    simp

theorem radical (π : A →+* R) (bar : A →+* A)
    (hS : IsPrimitiveRoot S (2*e)) (ht : IsPrimitiveRoot t M)
    (iS : bar S*S=1) (it : bar t*t=1)
    (hd : D₀=1 ∨ D₀=3) (dd : D₀ ∣ M) (hm : 0<M)
    (he : 0<e) (de : 4 ∣ e) (double : Bool) :
    ∃ c : A, c^2 = (if double then 2 else 1)*(D₀:A) ∧ bar c=c ∧
      π c = (if double then (π S)^(e/4)+(π S)^(3*(e/4))
        else (π S)^(if decide (D₀=3) then e/2 else 0)) := by
  let r := S^(e/4)
  have sr : r^4 = -1 := by unfold r;rw [←pow_mul,Nat.div_mul_cancel de,minus hS he]
  obtain ⟨si,bi,d,b⟩ := quarter bar sr (inverse_pow iS _)
  obtain ⟨c,sc,bc,pc⟩ := odd_root π bar si bi ht it hd dd hm
  have r₂ : S^(e/2)=r^2 := by unfold r;rw [←pow_mul,show e/4*2=e/2 by omega]
  have r₃ : S^(3*(e/4))=r^3 := by rw [mul_comm 3,pow_mul]
  cases double
  · refine ⟨c,by simpa using sc,bc,?_⟩
    rw [pc]
    simp only [Bool.false_eq_true,if_false]
    split
    · rw [←map_pow,r₂]
    · rw [pow_zero]
  · refine ⟨(r-r^3)*c,?_,?_,?_⟩
    · rw [mul_pow,d,sc];rfl
    · rw [map_mul,b,bc]
    have x : π (r-r^3) * π (r^2) = π (r-r^3) := by
      rw [←map_mul,show (r-r^3)*r^2 = r^3+r by linear_combination -r*sr,
        map_add,map_sub,CharTwo.sub_eq_add,add_comm]
    simp only [if_true,←map_pow,r₃]
    rw [map_mul,pc]
    split
    · rw [x,map_sub,CharTwo.sub_eq_add]
    · rw [mul_one,map_sub,CharTwo.sub_eq_add]

open FirstPrimes.SplitFamilies FirstPrimes.FiniteTwo

/-- Include the odd square multiplier, which disappears on reduction.
The same integral c works at all lifts, including inadmissible ones. -/
theorem coefficient {u : ℤ} {N a : ℕ} (π : A →+* R) (bar : A →+* A)
    (hS : IsPrimitiveRoot S (2*max 4 (2^a))) (ht : IsPrimitiveRoot t (conductor N D₀))
    (iS : bar S*S=1) (it : bar t*t=1)
    (on : Odd N) (hd : D₀=1 ∨ D₀=3) (hu : Odd u) (double : Bool) :
    ∃ c : A, (2*c)^2 = (parameter D₀ double u : A) ∧ bar c=c ∧
      ∀ l j, π (c*Z S t (conductor N D₀) N l j) =
        X (π S) (π t) (conductor N D₀) N (max 4 (2^a)) double (decide (D₀=3)) l j := by
  obtain ⟨om,_,_,dd⟩ := conductor_facts on hd
  obtain ⟨w,sw,bw,rw'⟩ := radical π bar hS ht iS it hd dd om.pos (by omega) (dyadic a).1 double
  refine ⟨(u:A)*w,?_,by rw [map_mul,map_intCast,bw],?_⟩
  · rw [mul_pow,mul_pow,sw,parameter]
    split <;> push_cast <;> ring
  · have u₁ : (u:R) = 1 := by
      obtain ⟨v,hv⟩ := hu
      rw [hv,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,two_mul,
        CharTwo.add_self_eq_zero,zero_add]
    intro l j
    rw [Z,X,map_mul,map_mul,map_intCast,u₁,one_mul,rw',map_mul,map_pow,map_pow]
    ring

#print axioms radical
#print axioms coefficient
end LatticeRoots
