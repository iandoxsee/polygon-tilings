import LatticeRows

/-! The odd and dyadic parts of the root of unity and the two real test units.
All constructions are integral, including the trace-one element.
Ian Doxsee used Astra 6.3 extensively. -/
namespace LatticeRoots
open Finset FirstPrimes FirstPrimes.LiftRows FirstPrimes.FiniteTwo FirstPrimes.LatticeRows

variable {A R : Type} [CommRing A] [CommRing R] {S t : A}
    {M N D₀ a e l j : ℕ} {double : Bool}

theorem conductor_facts (on : Odd N) (hd : D₀ = 1 ∨ D₀ = 3) :
    Odd (conductor N D₀) ∧ 1 < conductor N D₀ ∧ N ∣ conductor N D₀ ∧ D₀ ∣ conductor N D₀ := by
  by_cases h : N = 1
  · rw [conductor,if_pos h,h]
    rcases hd with rfl|rfl <;> decide
  rw [conductor,if_neg h]
  have od : Odd D₀ := by rcases hd with rfl|rfl <;> decide
  have om := Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr
    (on.mul od)).of_dvd_left (Nat.lcm_dvd_mul _ _))
  exact ⟨om,lt_of_lt_of_le (by have := on.pos; omega : 1 < N)
    (Nat.le_of_dvd om.pos (Nat.dvd_lcm_left _ _)), Nat.dvd_lcm_left _ _,Nat.dvd_lcm_right _ _⟩

theorem dyadic (a : ℕ) : 4 ∣ max 4 (2^a) ∧ ∃ r : ℕ, max 4 (2^a)=2^r := by
  by_cases h : 2 ≤ a
  · rw [max_eq_right (Nat.pow_le_pow_right (by decide : 0 < 2) h)]
    exact ⟨pow_dvd_pow 2 h, a,rfl⟩
  interval_cases a <;> exact ⟨by decide,2,by decide⟩

theorem inverse_pow {bar : A →+* A} {x : A} (h : bar x*x=1) (n : ℕ) :
    bar (x^n)*x^n=1 := by rw [map_pow,← mul_pow,h,one_pow]

theorem inverse_mul {bar : A →+* A} {x z : A} (h : bar x*x=1) (k : bar z*z=1) :
    bar (x*z)*(x*z)=1 := by
  rw [map_mul,mul_mul_mul_comm,h,k,one_mul]

def Z (S t : A) (M N l j : ℕ) := S^l*t^((M/N)*j)

theorem Z_inv {bar : A →+* A} (hS : bar S*S=1) (ht : bar t*t=1) (M N l j : ℕ) :
    bar (Z S t M N l j)*Z S t M N l j = 1 :=
  inverse_mul (inverse_pow hS _) (inverse_pow ht _)

theorem product {x z : A} {b : ℕ} (hx : IsPrimitiveRoot x b) (hz : IsPrimitiveRoot z N)
    (cp : b.Coprime N) : IsPrimitiveRoot (x*z) (b*N) := by
  rw [IsPrimitiveRoot.iff_orderOf, hx.eq_orderOf, hz.eq_orderOf]
  apply (Commute.all x z).orderOf_mul_eq_mul_orderOf_of_coprime
  rwa [←hx.eq_orderOf,←hz.eq_orderOf]

theorem dyadic_order (hS : IsPrimitiveRoot S (2*max 4 (2^a)))
    (hl : allowed a (max 4 (2^a)) double l) : IsPrimitiveRoot ((S^l)^2) (2^a) := by
  unfold allowed at hl
  by_cases h0 : a=0
  · subst a
    simp at hl
    simp [hl]
  by_cases h1 : a=1
  · subst a
    simp at hl
    rw [hl,←pow_mul]
    exact hS.pow (by decide) (by decide)
  have h : 2 ≤ a := by omega
  rw [if_neg h0,if_neg h1] at hl
  rw [max_eq_right (Nat.pow_le_pow_right (by decide : 0 < 2) h)] at hS
  rw [pow_right_comm]
  exact (hS.pow (by positivity) rfl).pow_of_coprime l
    ((Nat.coprime_two_right.mpr hl.1).pow_right a)

theorem Z_order (hS : IsPrimitiveRoot S (2*max 4 (2^a))) (ht : IsPrimitiveRoot t M)
    (hm : 0 < M) (dn : N ∣ M) (on : Odd N)
    (hl : allowed a (max 4 (2^a)) double l) (hj : j.Coprime N) :
    IsPrimitiveRoot ((Z S t M N l j)^2) (2^a*N) := by
  rw [Z,mul_pow,pow_mul t]
  have z : IsPrimitiveRoot (t^(M/N)) N := ht.pow hm (Nat.div_mul_cancel dn).symm
  exact product (dyadic_order hS hl)
    ((z.pow_of_coprime j hj).pow_of_coprime 2 (Nat.coprime_two_left.mpr on))
    ((Nat.coprime_two_left.mpr on).pow_left a)

variable [IsDomain A]

theorem minus (hS : IsPrimitiveRoot S (2*e)) (he : 0<e) : S^e = -1 :=
  (hS.pow (by omega) (mul_comm 2 e)).eq_neg_one_of_two_right

/-- An odd root yields an integral inverse by pairing successive powers. -/
theorem plus_unit (ht : IsPrimitiveRoot t M) (om : Odd M) (hm : 1<M) :
    IsUnit (1+t) := by
  have ht' := ht.geom_sum_eq_zero hm
  obtain ⟨n,rfl⟩ := om
  have f (n : ℕ) : 1+t ∣ (∑ i ∈ range (2*n+1),t^i)-1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1)+1=2*n+1+1+1 by omega,sum_range_succ,sum_range_succ]
      obtain ⟨r,hr⟩ := ih
      refine ⟨r+t^(2*n+1),?_⟩
      rw [pow_succ t (2*n+1)]
      linear_combination hr
  apply isUnit_of_dvd_one
  simpa [ht'] using f n

theorem mixed_unit (hS : IsPrimitiveRoot S (2*e)) (he : 0<e)
    (ht : IsPrimitiveRoot t M) (om : Odd M) (hm : 1<M) (cp : e.Coprime M) :
    IsUnit (1-S*t) := by
  have dv := one_sub_dvd_one_sub_pow (S*t) e
  rw [mul_pow,minus hS he,neg_one_mul,sub_neg_eq_add] at dv
  exact isUnit_of_dvd_one (dv.trans (plus_unit (ht.pow_of_coprime e cp) om hm).dvd)

/-- η=t/(1+t) has relative trace one even before reduction. -/
theorem eta (bar : A →+* A) (ht : IsPrimitiveRoot t M) (it : bar t*t=1)
    (om : Odd M) (hm : 1<M) : ∃ η : A, η*(1+t)=t ∧ η+bar η=1 := by
  have u := plus_unit ht om hm
  obtain ⟨η,e⟩ := (u.dvd : (1+t) ∣ t)
  have k : η*(1+t)=t := (mul_comm _ _).trans e.symm
  have b := congrArg bar k
  rw [map_mul,map_add,map_one] at b
  have f : bar η*(1+t)=1 := by
    calc
      _ = bar η*(1+bar t)*t := by rw [mul_assoc,add_mul,one_mul,it,add_comm t]
      _ = 1 := by rw [b,it]
  refine ⟨η,k,u.mul_left_inj.mp ?_⟩
  rw [add_mul,k,f,one_mul,add_comm]

omit [IsDomain A] in
/-- The same reality criterion works for both tests. -/
theorem symmetric_ratio (bar : A →+* A) {X Y p : A}
    (ix : bar X*X=1) (ip : bar p*p=1) (p2 : p^2*Y=X)
    (ux : IsUnit (1-X)) (uy : IsUnit (1-Y)) :
    ∃ V : A, IsUnit V ∧ bar V=V ∧ V*(1-X)=p*(1-Y) := by
  have up : IsUnit p := isUnit_of_dvd_one ⟨bar p,ip.symm.trans (mul_comm _ _)⟩
  obtain ⟨V,h⟩ := (ux.dvd : 1-X ∣ p*(1-Y))
  have e : V*(1-X)=p*(1-Y) := (mul_comm _ _).trans h.symm
  have uv : IsUnit V := isUnit_of_mul_isUnit_left (by rw [e]; exact up.mul uy)
  refine ⟨V,uv,ux.mul_left_inj.mp ?_,e⟩
  have k := congrArg bar e
  rw [map_mul,map_sub,map_one,map_mul,map_sub,map_one] at k
  have r : bar p*X=p*Y := by rw [←p2,sq,←mul_assoc,←mul_assoc,ip,one_mul]
  have w : bar Y*Y=1 := by
    have g := ix
    rw [←p2,map_mul,mul_mul_mul_comm,inverse_pow ip,one_mul] at g
    exact g
  have b := congrArg (fun x => x*X) k
  dsimp only at b
  rw [mul_assoc,sub_mul,one_mul,ix,mul_right_comm (bar p),r,mul_assoc,mul_sub Y,mul_one,
    mul_comm Y (bar Y),w] at b
  rw [e,←neg_inj,←mul_neg,←mul_neg,neg_sub,neg_sub]
  exact b

theorem test [CharP R 2] (π : A →+* R) (bar : A →+* A)
    (hS : IsPrimitiveRoot S (2*max 4 (2^a))) (ht : IsPrimitiveRoot t M)
    (iS : bar S*S=1) (it : bar t*t=1) (om : Odd M) (hm : 1<M) (pure : Bool) :
    ∃ V : A, IsUnit V ∧ bar V=V ∧ TestUnit (π S) (π t) (π V) pure := by
  let e := max 4 (2^a)
  have pos : 0 < e := by unfold e;omega
  obtain ⟨r,hr⟩ := (dyadic a).2
  have cp : e.Coprime M := by unfold e;rw [hr];exact (Nat.coprime_two_left.mpr om).pow_left r
  have x := mixed_unit hS pos ht om hm cp
  have ix := inverse_mul iS it
  cases pure
  · have y := mixed_unit hS pos (ht.pow_of_coprime 2 (Nat.coprime_two_left.mpr om)) om hm cp
    obtain ⟨w,hw⟩ := om
    have p : (t^w)^2*(S*t^2)=S*t := by
      have u : (t^w)^2*t=1 := by
        rw [←pow_mul,mul_comm w 2,←pow_succ,←hw,ht.pow_eq_one]
      linear_combination S*t*u
    obtain ⟨V,uv,rv,hv⟩ := symmetric_ratio bar ix (inverse_pow it w) p x y
    refine ⟨V,uv,rv,π (t^w),⟨w,map_pow π t w⟩,?_⟩
    have f := congrArg π hv
    simp only [map_mul,map_sub,map_one,map_pow,CharTwo.sub_eq_add] at f
    simpa only [map_pow,second,Bool.false_eq_true,if_false] using f
  · have cp3 : Nat.Coprime 3 (2*max 4 (2^a)) := by
      rw [hr,←pow_succ']
      exact (show Nat.Coprime 3 2 by decide).pow_right _
    have y := mixed_unit (hS.pow_of_coprime 3 cp3) pos ht om hm cp
    have ii : bar (bar S)*bar S=1 := by simpa using congrArg bar iS
    have p : (bar S)^2*(S^3*t)=S*t := by
      rw [show (bar S)^2*(S^3*t)=(bar S*S)^2*(S*t) by ring,iS,one_pow,one_mul]
    obtain ⟨V,uv,rv,hv⟩ := symmetric_ratio bar ix ii p x y
    refine ⟨V,uv,rv,π (bar S),?_,?_⟩
    · simpa only [map_mul,map_one] using congrArg π iS
    · have f := congrArg π hv
      simpa only [map_mul,map_sub,map_one,map_pow,CharTwo.sub_eq_add,second,if_true] using f

#print axioms Z_order
#print axioms eta
#print axioms test
end LatticeRoots
