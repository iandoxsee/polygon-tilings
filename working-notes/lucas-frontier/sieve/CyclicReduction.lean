import BinaryCyclotomic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-! Reduction of an integral cyclotomic power basis onto the cyclic ring.
Surjectivity follows by separating the two coprime orders. The cardinality
calculation then identifies the kernel, without assuming irreducibility
of a cyclotomic polynomial in characteristic two.

Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.CyclicReduction
open Finset Polynomial BinaryCyclotomic CyclicCoordinates AddMonoidAlgebra
noncomputable section
variable {K A : Type} [Field K] [CharP K 2] [CommRing A]
    {z : K} {M e b : ℕ} [NeZero M] [NeZero e]

abbrev R (M e : ℕ) := RingE (Base M) e

def U (M e : ℕ) : R M e := singleZeroRingHom (T M)

omit [NeZero e] [NeZero M] in
theorem S_pow (M e : ℕ) : S (Base M) e ^ e = 1 := by
  rw [power,ZMod.natCast_self]; rfl

omit [NeZero e] in
theorem U_pow (hz : IsPrimitiveRoot z M) : U M e ^ M = 1 := by
  rw [U,← map_pow,T_power hz,map_one]

omit [NeZero e] in
theorem root (hz : IsPrimitiveRoot z M) (om : Odd M) (pe : e = 2^b) :
    aeval (S (Base M) e * U M e) (cyclotomic (2*e*M) ℤ) = 0 := by
  have cp := (Nat.coprime_two_left.mpr om).pow_left b
  have ht := eval_T hz cp
  have eq := congrArg (singleZeroRingHom : Base M →+* R M e) ht
  rw [hom_eval₂,map_zero,map_pow,eval₂_eq_eval_map,map_cyclotomic] at eq
  have pp : 2*e = 2^(b+1) := by rw [pe,pow_succ']
  have nd : ¬ 2 ∣ M := by rw [Nat.odd_iff] at om; omega
  rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic,pp,
    cyclotomic_mul_prime_pow_eq _ nd (by omega : 0 < b+1),eval_pow,
    show 2^(b+1) - 2^(b+1-1) = 2^b by rw [pow_succ,Nat.add_sub_cancel]; omega]
  rw [← iterateFrobenius_def]
  rw [← eval₂_id,hom_eval₂,eval₂_eq_eval_map,map_cyclotomic,iterateFrobenius_def,
    mul_pow,show S (Base M) e ^ (2^b) = 1 by rw [← pe,S_pow],one_mul]
  exact eq

omit [NeZero e] [NeZero M] in
theorem extract {R : Type} [CommRing R] {s t : R} {m n : ℕ}
    (hs : s^m = 1) (ht : t^n = 1) (cop : m.Coprime n) (hn : 1 < n) :
    ∃ j : ℕ, (s*t)^j = t := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : Fact (1 < n) := ⟨hn⟩
  let j := m*((m : ZMod n)⁻¹).val
  have mod : j % n = 1 := by
    rw [← ZMod.val_natCast]
    unfold j
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime m n).mpr cop),ZMod.val_one]
  have eq := Nat.mod_add_div j n
  rw [mod] at eq
  refine ⟨j,?_⟩
  rw [mul_pow,show s^j = 1 by unfold j; rw [pow_mul,hs,one_pow],
    one_mul,← eq,pow_add,pow_one,pow_mul,ht,one_pow,mul_one]

omit [NeZero e] in
theorem onto (hz : IsPrimitiveRoot z M) (hm : 1 < M) (he : 1 < e) (cp : e.Coprime M)
    (π : A →+* R M e) (gen : S (Base M) e * U M e ∈ π.range) :
    Function.Surjective π := by
  have st : S (Base M) e ∈ π.range := by
    obtain ⟨j,h⟩ := extract (U_pow hz) (S_pow M e) cp.symm he
    rw [mul_comm] at h
    rw [← h]; exact π.range.pow_mem gen j
  have ut : U M e ∈ π.range := by
    obtain ⟨j,h⟩ := extract (S_pow M e) (U_pow hz) cp hm
    rw [← h]; exact π.range.pow_mem gen j
  have all (a : Base M) : singleZeroRingHom a ∈ π.range := by
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective a
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add,map_add]; exact π.range.add_mem hp hq
    | monomial i c =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,AdjoinRoot.mk_C,map_pow,AdjoinRoot.mk_X,
        map_mul,map_pow]
      apply π.range.mul_mem _ (π.range.pow_mem ut i)
      rw [← ZMod.natCast_zmod_val c,map_natCast,map_natCast]
      exact ⟨↑c.val,map_natCast π _⟩
  haveI : NeZero e := ⟨by omega⟩
  intro x
  change x ∈ π.range
  rw [expansion x]
  exact π.range.sum_mem (fun i _ => π.range.mul_mem (all _) (π.range.pow_mem st i))

/-- If an integral power basis maps onto a characteristic-two ring
of the expected size then the kernel is precisely twice the order. -/
theorem twice {D : Type} [CommRing D] [CharP D 2] [Finite D]
    (p : PowerBasis ℤ A) (π : A →+* D)
    (onto : Function.Surjective π) (card : Nat.card D = 2^p.dim)
    (x : A) (zero : π x = 0) : ∃ y, x = 2*y := by
  let bits (x : A) (i : Fin p.dim) : ZMod 2 := ↑(p.basis.repr x i)
  let f (a : Fin p.dim → ZMod 2) := ∑ i, ZMod.castHom (dvd_refl 2) D (a i) * π (p.basis i)
  have eq (u : A) : f (bits u) = π u := by
    unfold f bits
    simp only [map_intCast]
    calc
      _ = π (∑ i, p.basis.repr u i • p.basis i) := by
        rw [map_sum]
        apply sum_congr rfl
        intro i _
        rw [map_zsmul,zsmul_eq_mul]
      _ = π u := by rw [p.basis.sum_repr]
  have sur : Function.Surjective f := by
    intro d
    obtain ⟨u,rfl⟩ := onto d
    exact ⟨bits u, eq u⟩
  letI := Fintype.ofFinite D
  have inj : Function.Injective f := by
    apply ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,?_⟩).1
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_fun,Nat.card_zmod,
      Nat.card_fin,card]
  have bx : bits x = bits 0 := inj (by rw [eq,eq,zero,map_zero])
  have coeff (i : Fin p.dim) : ∃ a : ℤ, p.basis.repr x i = 2*a := by
    have v := congrFun bx i
    simp only [bits,map_zero,Finsupp.zero_apply,Int.cast_zero] at v
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp v
  choose a ha using coeff
  refine ⟨∑ i, a i • p.basis i,?_⟩
  calc
    x = ∑ i, p.basis.repr x i • p.basis i := (p.basis.sum_repr x).symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      rw [ha,zsmul_eq_mul,zsmul_eq_mul,Int.cast_mul,Int.cast_ofNat,mul_assoc]

omit [NeZero e] [NeZero M] in
theorem dimension (p : PowerBasis ℤ A) (om : Odd M) (pe : e = 2^b)
    (poly : minpoly ℤ p.gen = cyclotomic (2*e*M) ℤ) : p.dim = e*M.totient := by
  rw [← p.natDegree_minpoly,poly,natDegree_cyclotomic,pe,← pow_succ',
    Nat.totient_mul ((Nat.coprime_two_left.mpr om).pow_left (b+1)),
    Nat.totient_prime_pow_succ Nat.prime_two,show 2-1 = 1 by decide,mul_one]

omit [NeZero e] [NeZero M] in
theorem minus (p : PowerBasis ℤ A) {n : ℕ} (hn : 0 < n)
    (poly : minpoly ℤ p.gen = cyclotomic (2*n) ℤ) : p.gen ^ n = -1 := by
  have dvd := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (Nat.mem_properDivisors.mpr ⟨dvd_mul_left n 2,by omega⟩)
  have eq : (X : ℤ[X])^(2*n)-1 = (X^n-1)*(X^n+1) := by rw [pow_mul']; ring
  rw [eq] at dvd
  have nz : (X : ℤ[X])^n - 1 ≠ 0 := by
    intro h
    have d := congrArg natDegree (sub_eq_zero.mp h)
    rw [natDegree_X_pow,natDegree_one] at d
    omega
  have d := (mul_dvd_mul_iff_left nz).mp dvd
  obtain ⟨q,hq⟩ := d
  have r := minpoly.aeval ℤ p.gen
  rw [poly] at r
  have v := congrArg (aeval p.gen) hq
  rw [map_add,map_pow,aeval_X,map_one,map_mul,r,zero_mul] at v
  exact eq_neg_of_add_eq_zero_left v

omit [NeZero e] in
def reduce (p : PowerBasis ℤ A) (hz : IsPrimitiveRoot z M) (om : Odd M)
    (pe : e = 2^b) (poly : minpoly ℤ p.gen = cyclotomic (2*e*M) ℤ) : A →+* R M e :=
  (p.lift (S (Base M) e * U M e) (by rw [poly]; exact root hz om pe)).toRingHom

omit [NeZero e] in
theorem reduce_gen (p : PowerBasis ℤ A) (hz : IsPrimitiveRoot z M) (om : Odd M)
    (pe : e = 2^b) (poly : minpoly ℤ p.gen = cyclotomic (2*e*M) ℤ) :
    reduce p hz om pe poly p.gen = S (Base M) e * U M e :=
  p.lift_gen _ _

theorem onto_reduce (p : PowerBasis ℤ A) (hz : IsPrimitiveRoot z M) (om : Odd M)
    (hm : 1 < M) (pe : e = 2^b) (he : 2 ∣ e)
    (poly : minpoly ℤ p.gen = cyclotomic (2*e*M) ℤ) :
    Function.Surjective (reduce p hz om pe poly) := by
  have cp : e.Coprime M := by rw [pe]; exact (Nat.coprime_two_left.mpr om).pow_left b
  exact onto hz hm (by have := NeZero.ne e; omega) cp _ ⟨p.gen,reduce_gen p hz om pe poly⟩

omit [NeZero e] in
theorem half_reduce (p : PowerBasis ℤ A) (hz : IsPrimitiveRoot z M) (om : Odd M)
    (pe : e = 2^b) (he : 2 ∣ e) (poly : minpoly ℤ p.gen = cyclotomic (2*e*M) ℤ) :
    reduce p hz om pe poly (p.gen^(e/2*M)) = S (Base M) e ^ (e/2) := by
  rw [map_pow,reduce_gen,mul_pow,pow_mul' (U M e),U_pow hz,one_pow,mul_one]
  obtain ⟨r,hr⟩ := om
  rw [show e/2*M = e*r + e/2 by rw [hr,mul_add,mul_one,← mul_assoc,
    Nat.div_mul_cancel he],pow_add,pow_mul,S_pow,one_pow,one_mul]

theorem half_square (p : PowerBasis ℤ A) (he : 2 ∣ e)
    (poly : minpoly ℤ p.gen = cyclotomic (2*e*M) ℤ) :
    (p.gen^(e/2*M))^2 = -1 := by
  rw [← pow_mul,mul_right_comm,Nat.div_mul_cancel he]
  rw [mul_assoc] at poly
  exact minus p (Nat.mul_pos (NeZero.pos e) (NeZero.pos M)) poly

def lift (p : PowerBasis ℤ A) (hz : IsPrimitiveRoot z M) (om : Odd M) (hm : 1 < M)
    (pe : e = 2^b) (he : 2 ∣ e) (poly : minpoly ℤ p.gen = cyclotomic (2*e*M) ℤ) :
    (coordinates (traceData hz om hm) he).Lift A where
  π := reduce p hz om pe poly
  I := p.gen^(e/2*M)
  sq := half_square p he poly
  red := half_reduce p hz om pe he poly
  onto := onto_reduce p hz om hm pe he poly
  kernel := by
    letI := LatticeRows.finite_of_base (coordinates (traceData hz om hm) he)
    exact twice p _ (onto_reduce p hz om hm pe he poly)
      (by rw [dimension p om pe poly,ringCard])

omit [NeZero e] in
theorem invert (hz : IsPrimitiveRoot z M) :
    bar e (conj hz) (S (Base M) e * U M e) * (S (Base M) e * U M e) = 1 := by
  rw [S,U,singleZeroRingHom_apply,single_mul_single,one_mul,add_zero,
    bar_single,single_mul_single,neg_add_cancel,conj_inv hz]
  rfl

omit [NeZero e] in
theorem reduction_conj (p : PowerBasis ℤ A) (hz : IsPrimitiveRoot z M) (om : Odd M)
    (pe : e = 2^b) (poly : minpoly ℤ p.gen = cyclotomic (2*e*M) ℤ)
    (ρ : A →+* A) (inv : ρ p.gen * p.gen = 1) (x : A) :
    reduce p hz om pe poly (ρ x) = bar e (conj hz) (reduce p hz om pe poly x) := by
  let π := reduce p hz om pe poly
  let σ := bar e (conj hz)
  have h : π (ρ p.gen) = σ (π p.gen) := by
    have u : IsUnit (π p.gen) := isUnit_of_mul_isUnit_right (x:=π (ρ p.gen))
      (by rw [← map_mul,inv,map_one]; exact isUnit_one)
    apply u.mul_left_inj.mp
    rw [← map_mul,inv,map_one]
    exact (show σ (π p.gen) * π p.gen = 1 by
      unfold π σ; rw [reduce_gen]; exact invert hz).symm
  change π (ρ x) = σ (π x)
  rw [← p.basis.sum_repr x,map_sum,map_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul,p.basis_eq_pow,
    map_pow,map_pow,map_pow,map_pow,h]

#print axioms root
#print axioms onto
#print axioms twice
#print axioms lift
#print axioms reduction_conj
end
end FirstPrimes.CyclicReduction
