import SplitProduct

/-! A split factor is a unitary divisor, meaning it is coprime to its
complement. No ramification or unique factorization hypotheses are used.
The key identity is that differences of distinct n-th roots divide n.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SplitProduct
open Finset FirstPrimes.CyclotomicValuation FirstPrimes.SplitLucas FirstPrimes.SplitReturn

variable {R : Type} [CommRing R] {x y A Z W v : R} {n : ℕ} {P Q : ℤ}

private theorem cop_dvd {w : R} (h : IsCoprime A x) (d : w ∣ x) : IsCoprime A w := by
  obtain ⟨z,rfl⟩ := d
  exact h.of_mul_right_left

variable [IsDomain R]

theorem difference_dvd (hn : 0 < n) (hx : IsPrimitiveRoot x n)
    (hy : IsPrimitiveRoot y n) (ne : x ≠ y) : x-y ∣ (n:R) := by
  let t := x * rev n y
  have tn : t^n = 1 := by rw [show t = x * rev n y from rfl, mul_pow,hx.pow_eq_one,
    (rev_root hn hy).pow_eq_one,one_mul]
  have e : t ≠ 1 := by
    intro h
    apply ne
    calc
      x = t*y := by unfold t; rw [mul_assoc,rev_mul hn hy,mul_one]
      _ = y := by rw [h,one_mul]
  have z : ∑ i ∈ range n, t^i = 0 := by
    have eq := geom_sum_mul t n
    rw [tn,sub_self] at eq
    exact (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr e)
  have d : x-y ∣ t-1 := by
    refine ⟨rev n y,?_⟩
    rw [sub_mul,mul_comm y,rev_mul hn hy]
  have s : x-y ∣ ∑ i ∈ range n, (1-t^i) := by
    apply Finset.dvd_sum
    intro i _
    apply d.trans
    rw [← neg_sub (t^i) 1, dvd_neg,← geom_sum_mul]
    exact dvd_mul_left _ _
  simpa [sum_sub_distrib,z] using s

theorem cop_block (hn : 0 < n) (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y n)
    (neq : y ≠ x) (ninv : y ≠ rev n x) (an : IsCoprime A (n:R))
    (aq : IsCoprime A (Q:R)) (ab : A ∣ block P Q n x) :
    IsCoprime A (block P Q n y) := by
  have n2 : x ≠ rev n y := fun e => ninv
    (by rw [e,rev_rev hn hy])
  have c1 := cop_dvd an (difference_dvd hn hx hy neq.symm)
  have c2 := cop_dvd an (difference_dvd hn hx (rev_root hn hy) n2)
  have c3 : IsCoprime A (rev n x) := ⟨0,x,by rw [zero_mul,zero_add,mul_comm,rev_mul hn hx]⟩
  have c := ((aq.mul_right c1).mul_right c2).mul_right c3
  obtain ⟨d,ed⟩ := ab
  have h : (Q:R) * (x-y) * (x-rev n y) * rev n x + A*d = block P Q n y := by
    rw [← ed]
    unfold block
    linear_combination (Q:R)*(x-y-rev n y) * (rev_mul hn hx) +
      (Q:R)*rev n x * (rev_mul hn hy)
  exact h ▸ c.add_mul_left_right d

theorem square_rev (hn : 0 < n) (hw : Z*W = 1) (hz : IsPrimitiveRoot (Z^2) n) :
    rev n (Z^2) = W^2 := by
  apply mul_right_cancel₀ (hz.ne_zero hn.ne')
  rw [rev_mul hn hz,mul_comm (W^2), ← mul_pow,hw,one_pow]

theorem split_identity (hn : 0 < n) (hv : v^2 = (Q:R)) (hw : Z*W = 1)
    (hz : IsPrimitiveRoot (Z^2) n) :
    block P Q n (Z^2) = ((P:R)+v*(Z+W))*((P:R)-v*(Z+W)) := by
  rw [block,square_rev hn hw hz,← hv]
  linear_combination 2*v^2*hw

theorem cop_pair (hn : 2 < n) (hw : Z*W = 1) (hz : IsPrimitiveRoot (Z^2) n)
    (an : IsCoprime ((P:R)+v*(Z+W)) (n:R))
    (a2 : IsCoprime ((P:R)+v*(Z+W)) 2)
    (av : IsCoprime ((P:R)+v*(Z+W)) v) :
    IsCoprime ((P:R)+v*(Z+W)) ((P:R)-v*(Z+W)) := by
  have h : 0 < n := by omega
  have cd := cop_dvd an (difference_dvd h hz (rev_root h hz) (rev_ne hn hz).symm)
  rw [square_rev h hw hz,sq_sub_sq] at cd
  have k := ((a2.mul_right av).mul_right cd.of_mul_right_left).neg_right.add_mul_left_right 1
  convert k using 1
  ring

omit [IsDomain R] in
theorem failure_coprime_cast (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) (fail : ¬Witness P Q n) :
    IsCoprime (signedPart P (-Q) n : R) ((2:R)*n) := by
  have eo := outside co hp hd (dvd_trans (by decide) hq) (by omega) fail
  have cn : (signedPart P (-Q) n).natAbs.Coprime n := by
    apply Nat.coprime_of_dvd
    intro p prime hit pn
    exact failure_coprime_complete co hp hd hq hn fail prime pn (Int.natCast_dvd.mpr hit)
  have c2 : (signedPart P (-Q) n).natAbs.Coprime 2 := by
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    exact fun z => eo.1 (by simpa using Int.natCast_dvd.mpr z)
  have c : IsCoprime (signedPart P (-Q) n) ((↑(2*n:ℕ)):ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact (c2.mul_right cn).gcd_eq_one
  simpa using c.map (Int.castRingHom R)

variable [CharZero R]

/-- The selected factor and its complement generate the unit ideal,
for any choice of primitive root and either square root of Q. -/
theorem failure_unitary (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (hn : 3 < n) (fail : ¬Witness P Q n)
    (hv : v^2 = (Q:R)) (hw : Z*W = 1) (hz : IsPrimitiveRoot (Z^2) n) :
    ∃ D : R, (signedPart P (-Q) n : R) = ((P:R)+v*(Z+W))*D ∧
      IsCoprime ((P:R)+v*(Z+W)) D := by
  have h : 0 < n := by omega
  have cp := Int.isCoprime_iff_gcd_eq_one.mpr co
  obtain ⟨t,good,prod⟩ := chosen_pair cp hp hd (by omega) hz
  have eq := split_identity (P := P) h hv hw hz
  rw [eq,mul_assoc] at prod
  refine ⟨_,prod,?_⟩
  have c := failure_coprime_cast (R := R) co hp hd hq hn fail
  rw [prod] at c
  have an := c.of_mul_left_left.of_mul_right_right
  have a2 := c.of_mul_left_left.of_mul_right_left
  have pv : IsCoprime (P:R) (Q:R) := cp.map (Int.castRingHom R)
  rw [← hv,sq] at pv
  have av := pv.of_mul_right_left.add_mul_left_left (Z+W)
  apply (cop_pair (by omega) hw hz an a2 av).mul_right
  apply IsCoprime.prod_right
  intro y hy
  obtain ⟨r,e,f⟩ := good y hy
  exact cop_block h hz r e f an (by rw [← hv]; exact av.pow_right) ⟨_,eq⟩

#print axioms failure_unitary
end FirstPrimes.SplitProduct
