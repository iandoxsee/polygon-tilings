import SampleComplete

/-! A Lucas cyclotomic factor as an exact product of paired conjugates.
We identify the product in an algebraic closure of the fraction field,
then use injectivity to obtain equality in the original integral domain.
Each factor is indexed by a primitive root, not a choice of square root.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SplitProduct
open Finset Polynomial FirstPrimes.Lucas FirstPrimes.CyclotomicValuation
open FirstPrimes.SplitLucas

variable {R : Type} [CommRing R] [IsDomain R] {n : ℕ} {x y : R}

def rev (n : ℕ) (x : R) : R := x^(n-1)

omit [IsDomain R] in
theorem rev_mul (hn : 0 < n) (hx : IsPrimitiveRoot x n) :
    rev n x * x = 1 := by
  rw [rev, ← pow_succ,Nat.sub_add_cancel hn,hx.pow_eq_one]

omit [IsDomain R] in
theorem rev_root (hn : 0 < n) (hx : IsPrimitiveRoot x n) :
    IsPrimitiveRoot (rev n x) n :=
  hx.pow_of_coprime _ ((Nat.coprime_self_sub_left hn).mpr (Nat.coprime_one_left _))

theorem rev_rev (hn : 0 < n) (hx : IsPrimitiveRoot x n) : rev n (rev n x) = x := by
  apply mul_right_cancel₀ ((rev_root hn hx).ne_zero hn.ne')
  rw [rev_mul hn (rev_root hn hx),mul_comm x,rev_mul hn hx]

omit [IsDomain R] in
theorem rev_ne (hn : 2 < n) (hx : IsPrimitiveRoot x n) : rev n x ≠ x := by
  intro h
  have eq := rev_mul (by omega) hx
  rw [h, ← sq] at eq
  exact hn.not_ge (Nat.le_of_dvd (by decide) (hx.dvd_of_pow_eq_one 2 eq))

section Pair
variable [DecidableEq R]

private theorem erase_closed (hn : 0 < n) {s : Finset R}
    (prim : ∀ i ∈ s, IsPrimitiveRoot i n) (cl : ∀ i ∈ s, rev n i ∈ s)
    (hx : x ∈ s) :
    ∀ i ∈ (s.erase x).erase (rev n x), rev n i ∈ (s.erase x).erase (rev n x) := by
  intro i hi
  obtain ⟨a,b⟩ := mem_erase.mp hi
  obtain ⟨c,d⟩ := mem_erase.mp b
  have e := rev_rev hn (prim _ d)
  refine mem_erase.mpr ⟨fun z => c ?_,mem_erase.mpr ⟨fun z => a ?_,cl _ d⟩⟩
  · exact e.symm.trans ((congrArg (rev n) z).trans (rev_rev hn (prim _ hx)))
  · exact e.symm.trans (congrArg (rev n) z)

private theorem pairs {K : Type} [CommMonoid K] (hn : 2 < n)
    (f g : R → K) (fg : ∀ i, IsPrimitiveRoot i n → f i * f (rev n i) = g i)
    (s : Finset R) (prim : ∀ i ∈ s, IsPrimitiveRoot i n) (cl : ∀ i ∈ s, rev n i ∈ s) :
    ∃ t ⊆ s, ∏ i ∈ s, f i = ∏ i ∈ t, g i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with z|⟨a,ha⟩
    · exact ⟨s,Subset.rfl,by simp [z]⟩
    have r := prim a ha
    have b := mem_erase.mpr ⟨rev_ne hn r, cl a ha⟩
    have sub := Finset.ssubset_of_subset_of_ssubset (erase_subset (rev n a) _) (erase_ssubset ha)
    obtain ⟨t,st,prod⟩ := ih _ sub (fun i hi => prim i (sub.1 hi))
      (erase_closed (by omega) prim cl ha)
    have nt : a ∉ t := fun z => notMem_erase a s (mem_of_mem_erase (st z))
    refine ⟨insert a t,insert_subset ha (Subset.trans st sub.1),?_⟩
    rw [← mul_prod_erase _ f ha,← mul_prod_erase _ f b, ← mul_assoc,fg a r,
      prod_insert nt,prod]

end Pair

def block (P Q : ℤ) (n : ℕ) (x : R) : R :=
  (P:R)^2 - (Q:R)*(2+x+rev n x)

variable {P Q : ℤ} {K : Type} [Field K] [CharZero K]

private theorem split_product (hn : 1 < n) (hx : IsPrimitiveRoot x n)
    (ι : R →+* K) (inj : Function.Injective ι) {a b : K}
    (ha : a+b = P) (hb : a*b = Q) (ne : a ≠ b) (bn : b ≠ 0)
    (co : IsCoprime P Q) (nz : ∀ j, 0 < j → U P (-Q) j ≠ 0) :
    (signedPart P (-Q) n : K) = ∏ z ∈ primitiveRoots n R, (a - b*ι z) := by
  have hι := hx.map_of_injective inj
  let e : R ↪ K := ⟨ι,inj⟩
  have img : (primitiveRoots n R).map e = primitiveRoots n K := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact (mem_primitiveRoots (by omega)).mpr
        (((mem_primitiveRoots (by omega)).mp hj).map_of_injective (f := ι) inj)
    · rw [card_map,hι.card_primitiveRoots,hx.card_primitiveRoots]
  have eq := homogeneous ha hb (div_mul_cancel₀ a bn) ne nz (signed_factors co.neg_right nz) hn
  rw [eq,cyclotomic_eq_prod_X_sub_primitiveRoots hι,← img,prod_map,eval_prod,
    ← hx.card_primitiveRoots,← prod_const,← prod_mul_distrib]
  apply prod_congr rfl
  intro z _
  rw [eval_sub,eval_X,eval_C,mul_sub,mul_div_cancel₀ _ bn]
  rfl

omit [IsDomain R] [CharZero K] in
private theorem paired_block (hn : 0 < n) (ι : R →+* K) {a b : K}
    (ha : a+b = P) (hb : a*b = Q) (hx : IsPrimitiveRoot x n) :
    (a-b*ι x)*(a-b*ι (rev n x)) = ι (block P Q n x) := by
  have e : ι (rev n x)*ι x = 1 := by rw [← map_mul,rev_mul hn hx,map_one]
  unfold block
  rw [map_sub,map_pow,map_mul,map_add,map_add,map_ofNat,map_intCast,map_intCast,← ha,← hb]
  linear_combination b^2 * e

variable [CharZero R]

/-- A chosen inverse pair can be put first. Every remaining index y is
a primitive n-th root distinct from both x and its inverse. -/
theorem chosen_pair (co : IsCoprime P Q) (hp : P ≠ 0)
    (hd : 4*Q < P^2) (hn : 2 < n) (hx : IsPrimitiveRoot x n) :
    ∃ t : Finset R, (∀ y ∈ t, IsPrimitiveRoot y n ∧ y ≠ x ∧ y ≠ rev n x) ∧
      (signedPart P (-Q) n : R) = block P Q n x * ∏ y ∈ t, block P Q n y := by
  classical
  let L := AlgebraicClosure (FractionRing R)
  let ι : R →+* L := (algebraMap (FractionRing R) L).comp (algebraMap R (FractionRing R))
  have inj : Function.Injective ι :=
    (algebraMap (FractionRing R) L).injective.comp (IsFractionRing.injective R _)
  obtain ⟨a,b,ha,hb,bn⟩ : ∃ a b : L, a+b = P ∧ a*b = Q ∧ b ≠ 0 := by
    obtain ⟨a,b,ha,hb⟩ := FirstPrimes.CycloOrder.roots L P (-Q)
    rw [Int.cast_neg,neg_neg] at hb
    by_cases bn : b = 0
    · refine ⟨b,a,by rw [add_comm,ha],by rw [mul_comm,hb],fun z => ?_⟩
      exact (Int.cast_ne_zero.mpr hp : (P:L) ≠ 0) (by rw [← ha,z,bn,add_zero])
    exact ⟨a,b,ha,hb,bn⟩
  have ne : a ≠ b := by
    intro eq
    have d : ((P^2-4*Q:ℤ) : L) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    apply d
    push_cast
    rw [← ha, ← hb,eq]
    ring
  let f (i : R) := a-b*ι i
  let g (i : R) := ι (block P Q n i)
  have h : 0 < n := by omega
  have fg : ∀ i, IsPrimitiveRoot i n → f i * f (rev n i) = g i :=
    fun _ r => paired_block h ι ha hb r
  have prim : ∀ i ∈ primitiveRoots n R, IsPrimitiveRoot i n :=
    fun _ hi => (mem_primitiveRoots h).mp hi
  have cl : ∀ i ∈ primitiveRoots n R, rev n i ∈ primitiveRoots n R :=
    fun _ hi => (mem_primitiveRoots h).mpr (rev_root h (prim _ hi))
  have xi := (mem_primitiveRoots h).mpr hx
  have ri := mem_erase.mpr ⟨rev_ne hn hx,cl _ xi⟩
  obtain ⟨t,st,prod⟩ := pairs hn f g fg _
    (fun i hi => prim i (mem_of_mem_erase (mem_of_mem_erase hi))) (erase_closed h prim cl xi)
  refine ⟨t,?_,?_⟩
  · intro y hy
    obtain ⟨u,v⟩ := mem_erase.mp (st hy)
    obtain ⟨w,z⟩ := mem_erase.mp v
    exact ⟨prim y z,w,u⟩
  apply inj
  rw [map_intCast,map_mul,map_prod, split_product (by omega) hx ι inj ha hb ne bn co (nonzero hp hd)]
  change (∏ y ∈ primitiveRoots n R, f y) = g x * ∏ y ∈ t, g y
  rw [← mul_prod_erase _ f xi,← mul_prod_erase _ f ri, ← mul_assoc,fg x hx,prod]

#print axioms chosen_pair
end FirstPrimes.SplitProduct
