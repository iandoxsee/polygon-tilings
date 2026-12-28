import FirstPrimes.Recurrence
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Order test for a Lucas factor in §2. The input is the integer divisor
product, so even at ramified primes the proof needs no specialization
of a homogenized cyclotomic polynomial.

Write n = p^e * m with p not dividing m. Reduction of the Binet identity
and injectivity of Frobenius show that the order r of a/b divides m.
Put j = p^e * r and k = m/r. If j < n, cancellation in the divisor
product gives A n dividing the quotient U n / U j. By decimation this
quotient is the kth term of a new Lucas sequence whose roots a^j and
b^j coincide modulo p. Its value is k*(a^j)^(k-1), a unit since p does
not divide k. This contradicts p dividing A n and proves r = m.
All formulas use D for the coefficient written C in the manuscript. -/
namespace FirstPrimes.CycloOrder
open FirstPrimes.Lucas Polynomial
variable {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

theorem binet (P D : ℤ) (a b : K) (hs : a+b = P) (ht : a*b = -(D:K))
    (n : ℕ) : (a-b)*((U P D n : ℤ) : K) = a^n-b^n ∧ ((V P D n : ℤ) : K) = a^n+b^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U,V];ring
  | one => simp [U,V,hs]
  | more i ih jh =>
    rw [U.eq_3,V.eq_3]
    have hD : (D:K) = -(a*b) := by rw [ht,neg_neg]
    simp only [Int.cast_mul,Int.cast_add,Nat.succ_eq_add_one]
    rw [← hs,hD,jh.2,ih.2]
    constructor
    · linear_combination (a+b)*jh.1-a*b*ih.1
    · ring

theorem repeated (P D : ℤ) (x : K) (hs : (P:K) = x+x) (ht : (D:K) = -(x*x))
    (n : ℕ) : x*((U P D n : ℤ) : K) = (n:K)*x^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more i ih jh =>
    rw [U.eq_3]
    simp only [Int.cast_mul,Int.cast_add,Nat.cast_add,Nat.cast_ofNat,Nat.succ_eq_add_one]
    rw [hs,ht]
    push_cast at jh
    linear_combination (x+x)*jh-x*x*ih

theorem roots (K : Type) [Field K] [IsAlgClosed K] (P D : ℤ) :
    ∃ a b : K, a+b = P ∧ a*b = -(D:K) := by
  let f : K[X] := X^2-C (P:K)*X-C (D:K)
  have h : (C (P:K)*X).natDegree < (X^2 : K[X]).natDegree := by
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_C,natDegree_X,natDegree_X_pow]
    decide
  have hd : 0 < f.natDegree := by
    unfold f
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_sub_eq_left_of_natDegree_lt h,
      natDegree_X_pow]
    · decide
    · rw [natDegree_C,natDegree_sub_eq_left_of_natDegree_lt h,natDegree_X_pow]; decide
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root f (natDegree_pos_iff_degree_pos.mp hd).ne'
  simp only [f, IsRoot.def, eval_sub, eval_pow,eval_X,eval_mul,eval_C] at ha
  refine ⟨a,(P:K)-a, by ring, ?_⟩
  linear_combination -ha

theorem frob_bound (P D : ℤ) (a b : K) (hs : a+b = P) (ht : a*b = -(D:K))
    (hab : a*b ≠ 0) :
    orderOf (a/b) ∣ p-1 ∨ orderOf (a/b) ∣ p+1 := by
  have hsum : a^p+b^p = a+b := by
    rw [← add_pow_char, hs, ← frobenius_def, map_intCast]
  have hprod : a^p*b^p = a*b := by
    rw [← mul_pow, ht, ← frobenius_def, map_neg,map_intCast]
  have h : (a^p-a)*(a^p-b) = 0 := by
    linear_combination a^p*hsum - hprod
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
  rcases mul_eq_zero.mp h with kh|kh
  · have e := sub_eq_zero.mp kh
    have eb : b^p = b := by rw [e] at hsum; exact add_left_cancel hsum
    left
    apply orderOf_dvd_of_pow_eq_one
    apply mul_right_cancel₀ (div_ne_zero ha hb)
    rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, div_pow, e, eb, one_mul]
  · have e := sub_eq_zero.mp kh
    have eb : b^p = a := by rw [e,add_comm a b] at hsum; exact add_left_cancel hsum
    right
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ,div_pow,e,eb,div_mul_div_comm,mul_comm b a,div_self hab]


/-- Integer input supplied by the cyclotomic product formula. -/
def Factors (P D : ℤ) (A : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 0 < n → U P D n = ∏ i ∈ n.divisors.erase 1, A i

variable {P D : ℤ} {A : ℕ → ℤ} {n : ℕ}

theorem factor_split (h : Factors P D A) (hn : 1 < n) :
    U P D n = A n * ∏ i ∈ (n.divisors.erase 1).erase n, A i := by
  rw [h n (by omega), Finset.mul_prod_erase _ A
    (Finset.mem_erase.mpr ⟨hn.ne', Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩⟩)]

theorem cofactor (h : Factors P D A) (hn : 1 < n)
    (hu : U P D n ≠ 0) {j k : ℕ} (he : n = j*k) (hlt : j < n) :
    A n ∣ U (V P D j) (-(-D)^j) k := by
  have heq : U P D n = U P D j * U (V P D j) (-(-D)^j) k := by
    rw [he,U_mul]
  have hpos : j ≠ 0 := by intro hz; rw [hz,zero_mul] at he; omega
  have huj : U P D j ≠ 0 := by intro hz; rw [heq,hz,zero_mul] at hu; exact hu rfl
  apply (mul_dvd_mul_iff_left huj).mp
  rw [← heq, factor_split h hn, mul_comm _ (A n)]
  apply mul_dvd_mul_left
  rw [h j (by omega)]
  apply Finset.prod_dvd_prod_of_subset
  intro i hi
  obtain ⟨hi1,hi2⟩ := Finset.mem_erase.mp hi
  apply Finset.mem_erase.mpr
  refine ⟨ne_of_lt ((Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hi2).1).trans_lt hlt),
    Finset.mem_erase.mpr ⟨hi1, ?_⟩⟩
  exact Nat.divisors_subset_of_dvd (by omega) (show j ∣ n from ⟨k,he⟩) hi2

omit hp in
/-- If the two powers coincide at a proper divisor j, then every prime
of A n for which this happens divides the complementary index k. -/
theorem index_step (h : Factors P D A) (hn : 1 < n) (hu : U P D n ≠ 0)
    (hA : (p:ℤ) ∣ A n) (a b : K) (hs : a+b = P) (ht : a*b = -(D:K))
    (ha : a ≠ 0) {j k : ℕ} (he : n = j*k) (hlt : j < n) (eq : a^j = b^j) :
    p ∣ k := by
  have hr := (binet P D a b hs ht j).2
  rw [← eq] at hr
  have ht' : ((-(-D)^j : ℤ) : K) = -(a^j*a^j) := by
    rw [Int.cast_neg, Int.cast_pow,Int.cast_neg, ← ht, mul_pow,← eq]
  have hh := repeated (V P D j) (-(-D)^j) (a^j) hr ht' k
  rw [(CharP.intCast_eq_zero_iff K p _).mpr (hA.trans (cofactor h hn hu he hlt)),
    mul_zero] at hh
  exact (CharP.cast_eq_zero_iff K p k).mp ((mul_eq_zero.mp hh.symm).resolve_right
    (pow_ne_zero _ (pow_ne_zero _ ha)))

omit hp in
theorem power_eq (h : Factors P D A) (hn : 1 < n) (hA : (p:ℤ) ∣ A n)
    (a b : K) (hs : a+b = P) (ht : a*b = -(D:K)) :
    a^n = b^n := by
  have hu := (CharP.intCast_eq_zero_iff K p (U P D n)).mpr
    (hA.trans (by rw [factor_split h hn]; exact dvd_mul_right _ _))
  have h1 := (binet P D a b hs ht n).1
  rw [hu, mul_zero] at h1
  exact sub_eq_zero.mp h1.symm

omit hp in
theorem unit_roots (h : Factors P D A) (hn : 1 < n)
    (cop : IsCoprime P D) (hA : (p:ℤ) ∣ A n)
    (a b : K) (hs : a+b = P) (ht : a*b = -(D:K)) : a*b ≠ 0 := by
  have he := power_eq h hn hA a b hs ht
  intro z
  have h1 : a = 0 ∧ b = 0 := by
    rcases mul_eq_zero.mp z with h1|h1
    · rw [h1,zero_pow (by omega : n ≠ 0)] at he
      exact ⟨h1,pow_eq_zero he.symm⟩
    · rw [h1,zero_pow (by omega : n ≠ 0)] at he
      exact ⟨pow_eq_zero he,h1⟩
  rw [h1.1,h1.2,zero_add] at hs
  rw [ht,neg_eq_zero] at z
  exact (cop.map (Int.castRingHom K)).ne_zero_or_ne_zero.elim
    (fun h => h hs.symm) (fun h => h z)

/-- The exact order in any splitting field of characteristic p,
including when p divides the index or the discriminant. -/
theorem exact_order (h : Factors P D A) (hn : 1 < n) (hu : U P D n ≠ 0)
    (cop : IsCoprime P D) (hA : (p:ℤ) ∣ A n)
    (a b : K) (hs : a+b = P) (ht : a*b = -(D:K)) :
    orderOf (a/b) = ordCompl[p] n := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp (unit_roots h hn cop hA a b hs ht)
  have base : (a/b)^n = 1 := by
    rw [div_pow,power_eq h hn hA a b hs ht,div_self (pow_ne_zero _ hb)]
  let r := orderOf (a/b)
  have hd : r ∣ ordCompl[p] n := by
    apply orderOf_dvd_of_pow_eq_one
    apply (iterateFrobenius K p (n.factorization p)).injective
    rw [map_one,iterateFrobenius_def,← pow_mul,Nat.div_mul_cancel (Nat.ordProj_dvd _ _),base]
  obtain ⟨k,hk⟩ := hd
  have he : n = (ordProj[p] n * r) * k := by
    rw [mul_assoc, ← hk,Nat.ordProj_mul_ordCompl_eq_self]
  by_cases e : k = 1
  · rw [hk,e,mul_one]
  have hlt : ordProj[p] n * r < n := by
    have hj : ordProj[p] n * r ≠ 0 := by
      intro z; rw [z,zero_mul] at he; omega
    have hk' : k ≠ 0 := by intro z; rw [z,mul_zero] at he; omega
    exact lt_of_lt_of_eq (lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hj) (by omega : 1 < k)) he.symm
  have eq : a^(ordProj[p] n * r) = b^(ordProj[p] n * r) := by
    apply (div_eq_one_iff_eq (pow_ne_zero _ hb)).mp
    rw [← div_pow, ← orderOf_dvd_iff_pow_eq_one]
    exact dvd_mul_left _ _
  have dp := index_step h hn hu hA a b hs ht ha he hlt eq
  exact (Nat.not_dvd_ordCompl hp.out (by omega : n ≠ 0)
    (hk.symm ▸ (dvd_mul_of_dvd_right dp r : p ∣ r*k))).elim

theorem order_test (h : Factors P D A) (hn : 1 < n) (hu : U P D n ≠ 0)
    (cop : IsCoprime P D) (hA : (p:ℤ) ∣ A n) :
    ¬(p:ℤ) ∣ D ∧ (ordCompl[p] n ∣ p-1 ∨ ordCompl[p] n ∣ p+1) := by
  let F := AlgebraicClosure (ZMod p)
  obtain ⟨a,b,hs,ht⟩ := roots F P D
  have hab := unit_roots h hn cop hA a b hs ht
  constructor
  · intro hd
    exact hab (by rw [ht,(CharP.intCast_eq_zero_iff F p D).mpr hd,neg_zero])
  · rw [← exact_order h hn hu cop hA a b hs ht]
    exact frob_bound P D a b hs ht hab

/-- A prime outside the index has rank n and avoids the discriminant. -/
theorem primitive (h : Factors P D A) (hn : 1 < n) (hu : U P D n ≠ 0)
    (cop : IsCoprime P D) (hA : (p:ℤ) ∣ A n) (good : ¬ p ∣ n) :
    ¬(p:ℤ) ∣ P^2+4*D ∧ ∀ j : ℕ, (p:ℤ) ∣ U P D j ↔ n ∣ j := by
  let F := AlgebraicClosure (ZMod p)
  obtain ⟨a,b,hs,ht⟩ := roots F P D
  have hab := unit_roots h hn cop hA a b hs ht
  have hb := (mul_ne_zero_iff.mp hab).2
  have he := exact_order h hn hu cop hA a b hs ht
  rw [Nat.factorization_eq_zero_of_not_dvd good,pow_zero,Nat.div_one] at he
  have diff : a-b ≠ 0 := by
    intro eq
    have dvd : orderOf (a/b) ∣ 1 := orderOf_dvd_of_pow_eq_one
      (by rw [pow_one,sub_eq_zero.mp eq,div_self hb])
    rw [he] at dvd
    exact hn.ne' (Nat.eq_one_of_dvd_one dvd)
  constructor
  · intro bad
    have z := (CharP.intCast_eq_zero_iff F p _).mpr bad
    push_cast at z
    have e : (a-b)^2 = 0 := by
      rw [← hs,show (D:F) = -(a*b) by rw [ht,neg_neg]] at z
      linear_combination z
    exact diff (pow_eq_zero e)
  · intro j
    rw [← CharP.intCast_eq_zero_iff F p, ← he, orderOf_dvd_iff_pow_eq_one, div_pow,
      div_eq_one_iff_eq (pow_ne_zero _ hb)]
    conv_rhs => rw [← sub_eq_zero, ← (binet P D a b hs ht j).1,
      mul_eq_zero, or_iff_right diff]

theorem multiplicity (h : Factors P D A) (hn : 1 < n) (hu : U P D n ≠ 0)
    (cop : IsCoprime P D) (hA : (p:ℤ) ∣ A n) (good : ¬ p ∣ n) :
    (U P D n).natAbs.factorization p = (A n).natAbs.factorization p := by
  let F := AlgebraicClosure (ZMod p)
  let t := (n.divisors.erase 1).erase n
  have ht : ¬(p:ℤ) ∣ ∏ i ∈ t, A i := by
    rw [← CharP.intCast_eq_zero_iff F p,Int.cast_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi hz
    obtain ⟨hi0,hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨hi1,hi⟩ := Finset.mem_erase.mp hi
    have hid := (Nat.mem_divisors.mp hi).1
    have pos := Nat.pos_of_dvd_of_pos hid (by omega : 0 < n)
    have hpi := (CharP.intCast_eq_zero_iff F p _).mp hz
    have hd : (p:ℤ) ∣ U P D i := by
      rw [factor_split h (by omega : 1 < i)]
      exact dvd_mul_of_dvd_left hpi _
    exact hi0 (Nat.dvd_antisymm hid ((primitive h hn hu cop hA good).2 i |>.mp hd))
  have e := factor_split h hn
  rw [e] at hu ⊢
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hu
  rw [Int.natCast_dvd] at ht
  rw [Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr h1)
    (Int.natAbs_ne_zero.mpr h2),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd ht,add_zero]

theorem positive (hP : 0 < P) (hd : 0 < P^2+4*D) (hn : 0 < n) :
    0 < U P D n := by
  have aux (m : ℕ) : 0 ≤ U P D m ∧ P*U P D m < 2*U P D (m+1) := by
    induction m with
    | zero => simp [U]
    | succ m ih =>
      have h1 := mul_nonneg hP.le ih.1
      have h2 := ih.2
      have h3 := mul_lt_mul_of_pos_left h2 hP
      have h4 := mul_nonneg hd.le ih.1
      exact ⟨by omega, by rw [U.eq_3]; linarith only [h3,h4]⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := aux k
  have h' := mul_nonneg hP.le h.1
  change 0 < U P D (k+1)
  omega

/-- The only possible odd prime shared by the factor and the index
is the largest odd prime of the index. -/
theorem largest (h : Factors P D A) (hn : 1 < n) (hu : U P D n ≠ 0)
    (cop : IsCoprime P D) (hA : (p:ℤ) ∣ A n) (odd : p%2 = 1)
    {q : ℕ} (hq : q.Prime) (hq' : q%2 = 1) (hqn : q ∣ n) : q ≤ p := by
  by_contra! lt
  have hpd : ¬p ∣ q := by
    intro d
    exact lt.ne' ((hq.dvd_iff_eq hp.out.ne_one).mp d)
  have hqdiv := Nat.dvd_ordCompl_of_dvd_not_dvd hqn hpd
  have pp := hp.out.one_lt
  rcases (order_test h hn hu cop hA).2 with hd|hd
  · have := Nat.le_of_dvd (by omega : 0 < p-1) (hqdiv.trans hd)
    omega
  · have := Nat.le_of_dvd (by omega : 0 < p+1) (hqdiv.trans hd)
    omega

theorem avoid_two (h : Factors P D A) (hn : 1 < n) (hu : U P D n ≠ 0)
    (cop : IsCoprime P D) {m : ℕ} (hm : m ∣ n) (odd : ¬2 ∣ m) (big : 3 < m) :
    ¬(2:ℤ) ∣ A n := by
  intro hA
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd := Nat.dvd_ordCompl_of_dvd_not_dvd hm odd
  rcases (order_test (p := 2) h hn hu cop (by simpa using hA)).2 with e|e
  · have := Nat.le_of_dvd (by decide : 0 < 2-1) (hd.trans e)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 2+1) (hd.trans e)
    omega

/-- With the product formula and a positive discriminant, any prime of A n
other than the greatest odd index prime is primitive with full multiplicity
whenever the index has an odd divisor greater than three. -/
theorem outside_largest (h : Factors P D A) (hn : 1 < n)
    (hP : 0 < P) (disc : 0 < P^2+4*D) (cop : IsCoprime P D) (hA : (p:ℤ) ∣ A n)
    {m : ℕ} (hm : m ∣ n) (odd : ¬2 ∣ m) (big : 3 < m)
    {q : ℕ} (hq : q.Prime) (hq' : q%2 = 1) (hqn : q ∣ n)
    (greatest : ∀ r : ℕ, r.Prime → r%2 = 1 → r ∣ n → r ≤ q)
    (hne : p ≠ q) :
    ¬(p:ℤ) ∣ P^2+4*D ∧ (∀ j : ℕ, (p:ℤ) ∣ U P D j ↔ n ∣ j) ∧
    (U P D n).natAbs.factorization p = (A n).natAbs.factorization p := by
  have hu := (positive hP disc (by omega : 0 < n)).ne'
  have h2 : p ≠ 2 := by
    intro e
    apply avoid_two h hn hu cop hm odd big
    simpa [e] using hA
  have hpo : p%2 = 1 := hp.out.eq_two_or_odd.resolve_left h2
  have good : ¬ p ∣ n := fun d => hne (le_antisymm (greatest p hp.out hpo d)
    (largest h hn hu cop hA hpo hq hq' hqn))
  obtain ⟨h1,h2'⟩ := primitive h hn hu cop hA good
  exact ⟨h1,h2',multiplicity h hn hu cop hA good⟩

end FirstPrimes.CycloOrder
