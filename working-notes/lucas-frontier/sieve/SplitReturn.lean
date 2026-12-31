import SplitLucas
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! The return-prime argument in §1 of split-four.md.
Ian Doxsee used Astra 6.3 extensively. The precise sampled Jacobi input
from Granville, Corollary 6.3, remains an explicit hypothesis. -/
namespace FirstPrimes.SplitReturn
open FirstPrimes.Lucas FirstPrimes.CycloOrder FirstPrimes.CyclotomicValuation
open FirstPrimes.SplitLucas NumberTheorySymbols

variable {P C : ℤ} {A : ℕ → ℤ} {m n r p : ℕ}

def T (P C : ℤ) (d k : ℕ) := U (V P C d) (-(-C)^d) k

/-- For every sampled sequence and prime denominator index, the nonzero
symbol depends only on the parity of the numerator index. -/
def SampleLaw (P C : ℤ) : Prop :=
  ∀ d p i j : ℕ, 0 < d → p.Prime → Odd p → ¬p ∣ i → ¬p ∣ j → i%2 = j%2 →
    J(T P C d i | (T P C d p).natAbs) ≠ 0 ∧
    J(T P C d i | (T P C d p).natAbs) = J(T P C d j | (T P C d p).natAbs)

private theorem splitT (nz : ∀ j, 0 < j → U P C j ≠ 0)
    {d : ℕ} (hd : 0 < d) (a b : ℕ) :
    T P C d (a*b) = T P C d a * T P C (d*a) b := by
  apply mul_left_cancel₀ (nz _ hd)
  unfold T
  rw [← U_mul, ← mul_assoc (U P C d), ← U_mul, ← U_mul, mul_assoc]

private theorem strip {s : Finset ℕ} {x : ℤ} (nz : ∏ i ∈ s, A i ≠ 0)
    (ht : ∀ i ∈ s, J(x | (A i).natAbs) = 1) :
    J(x | (∏ i ∈ s, A i).natAbs) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at nz ⊢
    obtain ⟨i,j⟩ := mul_ne_zero_iff.mp nz
    rw [Int.natAbs_mul, jacobiSym.mul_right' x (Int.natAbs_ne_zero.mpr i)
      (Int.natAbs_ne_zero.mpr j), ht a (by simp), one_mul]
    exact ih j fun k hk => ht k (Finset.mem_insert_of_mem hk)

/-- Divisor induction avoids Möbius inversion and handles all repeated
index factors. The numerator stays fixed throughout the induction. -/
theorem final_symbol (fac : Factors P C A) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (law : SampleLaw P C) (hp : p.Prime) (op : Odd p) (hr : Odd r)
    (pr : ¬p ∣ r) (hm : 0 < m) : J(T P C m r | (A (m*p)).natAbs) = 1 := by
  suffices H : ∀ d a : ℕ, m = d*a → ¬p ∣ a →
      J(T P C m r | (A (d*p)).natAbs) = 1 from
    H m 1 (mul_one _).symm hp.not_dvd_one
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a ma pa
    have hd : 0 < d := Nat.pos_of_dvd_of_pos ⟨a,ma⟩ hm
    have dp := lt_mul_of_one_lt_right hd hp.one_lt
    have dn := nz _ (hd.trans dp)
    have sym : J(T P C m r | (T P C d p).natAbs) = 1 := by
      obtain ⟨ne,eq⟩ := law d p a (a*r) hd hp op pa
        (fun z => (hp.dvd_mul.mp z).elim pa pr) (by rw [Nat.mul_mod, Nat.odd_iff.mp hr]; simp)
      rw [splitT nz hd, ← ma, jacobiSym.mul_left] at eq
      exact mul_left_cancel₀ ne (eq.symm.trans (mul_one _).symm)
    let s := (d*p).divisors.erase 1 \ d.divisors.erase 1
    have sub : d.divisors.erase 1 ⊆ (d*p).divisors.erase 1 :=
      Finset.erase_subset_erase _ (Nat.divisors_subset_of_dvd (by omega) (dvd_mul_right _ _))
    have prod : T P C d p = ∏ i ∈ s, A i := by
      apply mul_left_cancel₀ (nz _ hd)
      unfold T
      rw [← U_mul, fac _ (by omega), fac d hd, mul_comm _ (∏ i ∈ s, A i), Finset.prod_sdiff sub]
    have top : d*p ∈ s := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by omega,
        Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩⟩, fun e => ?_⟩
      exact dp.not_ge (Nat.le_of_dvd hd (Nat.mem_divisors.mp (Finset.mem_erase.mp e).2).1)
    have tn : T P C d p ≠ 0 := (mul_ne_zero_iff.mp (U_mul P C d p ▸ dn :
      U P C d * T P C d p ≠ 0)).2
    rw [prod, ← Finset.mul_prod_erase _ A top] at tn sym
    obtain ⟨i,j⟩ := mul_ne_zero_iff.mp tn
    rw [Int.natAbs_mul, jacobiSym.mul_right' _ (Int.natAbs_ne_zero.mpr i)
      (Int.natAbs_ne_zero.mpr j), strip j, mul_one] at sym
    · exact sym
    intro k hk
    obtain ⟨neq,mem⟩ := Finset.mem_erase.mp hk
    obtain ⟨w,v⟩ := Finset.mem_sdiff.mp mem
    obtain ⟨one,w⟩ := Finset.mem_erase.mp w
    obtain ⟨l,kl⟩ := (Nat.mem_divisors.mp w).1
    have kd : ¬ k ∣ d := fun b => v (Finset.mem_erase.mpr
      ⟨one,Nat.mem_divisors.mpr ⟨b,hd.ne'⟩⟩)
    have pl : ¬p ∣ l := by
      rintro ⟨j,rfl⟩
      exact kd ⟨j,mul_right_cancel₀ hp.ne_zero (kl.trans (by ring))⟩
    obtain ⟨u,ku⟩ := (hp.dvd_mul.mp (show p ∣ k*l from kl ▸ dvd_mul_left p d)).resolve_right pl
    have du : d = u*l := mul_right_cancel₀ hp.ne_zero (kl.trans (by rw [ku]; ring))
    have lt : u < d := by
      have le := Nat.le_of_dvd hd (show u ∣ d from ⟨l,du⟩)
      exact lt_of_le_of_ne le fun eq => neq (by rw [ku,eq,mul_comm])
    rw [ku,mul_comm p]
    exact ih u lt (l*a) (by rw [ma,du,mul_assoc]) fun b => (hp.dvd_mul.mp b).elim pl pa

/-- The repeated-root formula modulo an arbitrary divisor of the
discriminant. Scaling by powers of two avoids all division. -/
theorem scaled {B D : ℤ} {s : ℕ} (ds : (s:ℤ) ∣ B^2+4*D) (k : ℕ) :
    (2:ZMod s)^k * ((U B D (k+1) : ℤ) : ZMod s) = ((k:ZMod s)+1)*B^k := by
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ds
  push_cast at z
  induction k using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]; ring
  | more k ih jh =>
    rw [U.eq_3 B D (k+1)]
    simp only [Int.cast_mul, Int.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.succ_eq_add_one] at ih jh ⊢
    linear_combination 2*(B:ZMod s)*jh + 4*(D:ZMod s)*ih +
      ((k:ZMod s)+1)*B^k*z

private theorem nonsquare_lift (hp : p.Prime) (op : Odd p) :
    ∃ r : ℕ, Odd r ∧ ¬ p ∣ r ∧ ¬IsSquare (r : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,nx⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; have := Nat.odd_iff.mp op; omega)
  obtain ⟨r,o,eq⟩ : ∃ r : ℕ, Odd r ∧ (r : ZMod p) = x := by
    rcases Nat.even_or_odd x.val with e|o
    · exact ⟨x.val+p, e.add_odd op, by simp⟩
    · exact ⟨x.val,o,ZMod.natCast_zmod_val x⟩
  refine ⟨r,o,fun pr => nx ?_,eq.symm ▸ nx⟩
  rw [← eq, (ZMod.natCast_eq_zero_iff _ _).mpr pr]
  exact ⟨0,by simp⟩

theorem local_symbol (hp : p.Prime) (op : Odd p)
    (ds : (p:ℤ) ∣ (V P C m)^2+4*(-(-C)^m)) (unitV : ¬(p:ℤ) ∣ V P C m) :
    ∃ r : ℕ, Odd r ∧ ¬ p ∣ r ∧ J(T P C m r | p) = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,or,pr,nr⟩ := nonsquare_lift hp op
  refine ⟨r,or,pr,ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr ?_⟩
  obtain ⟨k,rfl⟩ := or
  rintro ⟨y,hy⟩
  unfold T at hy
  have h := scaled ds (2*k)
  rw [hy, pow_mul', pow_mul', sq, sq] at h
  apply nr
  refine ⟨((2:ZMod p)^k * y)/((V P C m : ℤ) : ZMod p)^k, ?_⟩
  rw [← sq, div_pow, eq_div_iff (pow_ne_zero _ (pow_ne_zero _
      (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp unitV)))]
  push_cast at h ⊢
  linear_combination -h

/-- A prime already dividing U_m cannot divide T_p(m) twice. -/
theorem lift_once (hp : p.Prime) (old : (p:ℤ) ∣ U P C m)
    (unitV : ¬(p:ℤ) ∣ V P C m) : ¬ (p:ℤ)^2 ∣ T P C m p := by
  intro h
  have ds : ((p^2:ℕ):ℤ) ∣ (V P C m)^2+4*(-(-C)^m) := by
    rw [sampled_discriminant,Nat.cast_pow]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd old _) _
  have e := scaled ds (p-1)
  have eq := Nat.sub_add_cancel hp.pos
  rw [eq, ← Nat.cast_succ, Nat.succ_eq_add_one, eq] at e
  unfold T at h
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using h), mul_zero] at e
  have dd := (ZMod.intCast_zmod_eq_zero_iff_dvd
    ((p:ℤ)*(V P C m)^(p-1)) (p^2)).mp (by push_cast; exact e.symm)
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,sq] at dd
  exact unitV (Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow
    (Nat.dvd_of_mul_dvd_mul_left hp.pos dd)))

private theorem square_of_even {b : ℕ} (nz : b ≠ 0)
    (ev : ∀ q : ℕ, q.Prime → Even (b.factorization q)) : ∃ y : ℕ, b = y^2 := by
  refine ⟨∏ q ∈ b.factorization.support, q^(b.factorization q / 2), ?_⟩
  rw [← Finset.prod_pow]
  apply (Nat.factorization_prod_pow_eq_self nz).symm.trans
  apply Finset.prod_congr rfl
  intro q hq
  have prime : q.Prime := by
    by_contra e
    exact (Finsupp.mem_support_iff.mp hq) (Nat.factorization_eq_zero_of_non_prime b e)
  rw [← pow_mul]
  obtain ⟨k,ek⟩ := ev q prime
  exact congrArg (fun j : ℕ => q^j) (by omega)

private theorem shape (fac : Factors P C A) (hn : 1 < n)
    (nz : U P C n ≠ 0) (cop : IsCoprime P C) (eo : EvenOutside (A n) n)
    (hp : p.Prime) (pn : p ∣ n) (hit : (p:ℤ) ∣ A n)
    (once : ¬(p:ℤ)^2 ∣ A n) :
    ∃ y : ℕ, (A n).natAbs = p*y^2 ∧ y ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have op : p%2 = 1 := hp.eq_two_or_odd.resolve_left fun e => eo.1 (by simpa [e] using hit)
  have an : (A n).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (mul_ne_zero_iff.mp (factor_split fac hn ▸ nz :
      A n * ∏ i ∈ (n.divisors.erase 1).erase n, A i ≠ 0)).1
  obtain ⟨b,eq⟩ := Int.natCast_dvd.mp hit
  have bn := (mul_ne_zero_iff.mp (eq ▸ an : p*b ≠ 0)).2
  suffices ev : ∀ q : ℕ, q.Prime → Even (b.factorization q) by
    obtain ⟨y,ey⟩ := square_of_even bn ev
    exact ⟨y,by rw [eq,ey],fun z => bn (by rw [ey,z]; decide)⟩
  intro q hq
  by_cases qb : q ∣ b
  · haveI : Fact q.Prime := ⟨hq⟩
    have qa := Int.natCast_dvd.mpr (show q ∣ (A n).natAbs by rw [eq]; exact dvd_mul_of_dvd_right qb _)
    have oq := hq.eq_two_or_odd.resolve_left fun e => eo.1 (by simpa [e] using qa)
    have neq : q ≠ p := by
      rintro rfl
      apply once
      rw [← Nat.cast_pow,Int.natCast_dvd,eq,sq]
      exact mul_dvd_mul_left _ qb
    have qn : ¬ q ∣ n := fun z => neq (le_antisymm
      (largest fac hn nz cop hit op hq oq z) (largest fac hn nz cop qa oq hp op pn))
    have e := eo.2 q hq qn
    rw [eq,Nat.factorization_mul hp.ne_zero bn,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun d => neq ((hp.dvd_iff_eq hq.ne_one).mp d).symm),
      zero_add] at e
    exact e
  rw [Nat.factorization_eq_zero_of_not_dvd qb]
  exact ⟨0,rfl⟩


/-- Retain one further term modulo p² when only one factor of p is
known to divide the discriminant. -/
theorem scaled_second {B D : ℤ} (ds : (p:ℤ) ∣ B^2+4*D) (k : ℕ) :
    6*(B:ZMod (p^2))^2*2^k * ((U B D (k+1) : ℤ) : ZMod (p^2)) =
    ((k:ZMod (p^2))+1)*B^k*(6*B^2+k*((k:ZMod (p^2))-1)*(B^2+4*D)) := by
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd ((B^2+4*D)^2) (p^2)).mpr
    (by rw [Nat.cast_pow]; exact pow_dvd_pow_of_dvd ds _)
  push_cast at z
  induction k using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]; ring
  | more k ih jh =>
    rw [U.eq_3 B D (k+1)]
    simp only [Int.cast_mul, Int.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.succ_eq_add_one] at ih jh ⊢
    linear_combination 2*(B:ZMod (p^2))*jh + 4*(D:ZMod (p^2))*ih +
      ((k:ZMod (p^2))+1)*B^k*k*((k:ZMod (p^2))-1)*z

theorem large_lift (hp : p.Prime) (big : 3 < p) {B D : ℤ}
    (ds : (p:ℤ) ∣ B^2+4*D) (nb : ¬ (p:ℤ) ∣ B) : ¬ (p:ℤ)^2 ∣ U B D p := by
  intro h
  have e := scaled_second ds (p-1)
  have eq := Nat.sub_add_cancel hp.pos
  rw [eq, ← Nat.cast_succ, Nat.succ_eq_add_one, eq,
    (ZMod.intCast_zmod_eq_zero_iff_dvd (U B D p) _).mpr (by simpa using h), mul_zero] at e
  let f : ℤ := 6*B^2+((p-1:ℕ):ℤ)*(((p-1:ℕ):ℤ)-1)*(B^2+4*D)
  have dd := (ZMod.intCast_zmod_eq_zero_iff_dvd
    ((p:ℤ)*(B^(p-1)*f)) (p^2)).mp (by unfold f; push_cast; rw [← mul_assoc]; exact e.symm)
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast,sq,Int.natAbs_mul,Int.natAbs_pow] at dd
  have hit := hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos dd)
  have pf : (p:ℤ) ∣ f := Int.natCast_dvd.mpr
    (hit.resolve_left fun e => nb (Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow e)))
  have d := (dvd_add_left (dvd_mul_of_dvd_right ds _)).mp pf
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_pow] at d
  rcases hp.dvd_mul.mp d with t|t
  · rcases hp.dvd_mul.mp (show p ∣ 2*3 from t) with z|z
    · have := Nat.le_of_dvd (by decide) z; omega
    · have := Nat.le_of_dvd (by decide) z; omega
  · exact nb (Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow t))

private theorem old_or_large (fac : Factors P C A) (hn : 3 < m*p)
    (nz : U P C (m*p) ≠ 0) (cop : IsCoprime P C) (hp : p.Prime)
    (hit : (p:ℤ) ∣ A (m*p)) :
    (p:ℤ) ∣ (V P C m)^2+4*(-(-C)^m) ∧ ((p:ℤ) ∣ U P C m ∨ 3 < p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let F := AlgebraicClosure (ZMod p)
  have one : 1 < m*p := by omega
  obtain ⟨a,b,hs,ht⟩ := roots F P C
  have eq : a^m = b^m := by
    apply (frobenius F p).injective
    rw [frobenius_def,frobenius_def, ← pow_mul, ← pow_mul]
    exact power_eq fac one hit a b hs ht
  have e := binet P C a b hs ht m
  constructor
  · apply (CharP.intCast_eq_zero_iff F p _).mp
    push_cast
    rw [e.2,← ht,mul_pow,eq]
    ring
  by_cases ne : a ≠ b
  · left
    have z := e.1
    rw [eq,sub_self] at z
    exact (CharP.intCast_eq_zero_iff F p _).mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ne))
  have ha := (mul_ne_zero_iff.mp (unit_roots fac one cop hit a b hs ht)).1
  have same := not_ne_iff.mp ne
  by_cases pm : p ∣ m
  · left
    have r := repeated P C a (hs.symm.trans (by rw [same]))
      (by rw [same] at ht ⊢; rw [ht,neg_neg]) m
    rw [(CharP.cast_eq_zero_iff F p m).mpr pm,zero_mul] at r
    exact (CharP.intCast_eq_zero_iff F p _).mp ((mul_eq_zero.mp r).resolve_left ha)
  have d := Nat.dvd_ordCompl_of_dvd_not_dvd (dvd_mul_right m p) pm
  rw [← exact_order fac one nz cop hit a b hs ht,← same,div_self ha,orderOf_one] at d
  right
  simpa [Nat.eq_one_of_dvd_one d] using hn

/-- For odd p, a return forces a new odd valuation, assuming the sampled
Jacobi law. This does not assume any bound on the number of prime factors
of m. -/
theorem exclude_return (fac : Factors P C A) (nz : ∀ j, 0 < j → U P C j ≠ 0)
    (cop : IsCoprime P C) (law : SampleLaw P C)
    (eo : EvenOutside (A (m*p)) (m*p)) (hp : p.Prime) (hm : 0 < m)
    (big : 3 < m*p) : ¬ (p:ℤ) ∣ A (m*p) := by
  intro hit
  haveI : Fact p.Prime := ⟨hp⟩
  have op := hp.odd_of_ne_two fun e => eo.1 (by simpa [e] using hit)
  have lt := lt_mul_of_one_lt_right hm hp.one_lt
  have hn : 1 < m*p := by omega
  have un := nz _ (hm.trans lt)
  have pn := (order_test fac hn un cop hit).1
  obtain ⟨ds,old⟩ := old_or_large fac big un cop hp hit
  have unitV : ¬ (p:ℤ) ∣ V P C m := by
    intro bad
    have d := (dvd_add_right (dvd_pow bad (by decide : 2 ≠ 0))).mp ds
    rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_pow,Int.natAbs_neg] at d
    rcases hp.dvd_mul.mp d with h|h
    · have f : p ∣ 2^2 := h
      have z := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow f)
      have := Nat.odd_iff.mp op
      omega
    · exact pn (Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow h))
  have once : ¬(p:ℤ)^2 ∣ A (m*p) := fun h =>
    old.elim (fun d => lift_once hp d unitV (h.trans (cofactor fac hn un rfl lt)))
      (fun g => large_lift hp g ds unitV (h.trans (cofactor fac hn un rfl lt)))
  obtain ⟨y,eq,yn⟩ := shape fac hn un cop eo hp (dvd_mul_left _ _) hit once
  obtain ⟨r,odd,pr,neg⟩ := local_symbol hp op ds unitV
  have one := final_symbol fac nz law hp op odd pr hm
  rw [eq,jacobiSym.mul_right' _ hp.ne_zero (pow_ne_zero _ yn),neg,jacobiSym.pow_right] at one
  have := sq_nonneg J(T P C m r | y)
  omega

/-- Under the sampled Jacobi law, a failure above three excludes *every*
index prime from the final factor, including orders one and two. -/
theorem failure_coprime {Q : ℤ} (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (law : SampleLaw P (-Q)) (hn : 3 < n) (fail : ¬Witness P Q n)
    (prime : p.Prime) (pn : p ∣ n) : ¬ (p:ℤ) ∣ signedPart P (-Q) n := by
  have cop := (Int.isCoprime_iff_gcd_eq_one.mpr co).neg_right
  have nz := nonzero hp hd
  obtain ⟨m,em⟩ := pn
  rw [mul_comm] at em
  subst n
  have hm := Nat.pos_of_dvd_of_pos (dvd_mul_right m p) (by omega : 0 < m*p)
  exact exclude_return (signed_factors cop nz) nz cop law
    (outside co hp hd (dvd_trans (by decide) hq) (by omega) fail) prime hm hn

#print axioms final_symbol
#print axioms lift_once
#print axioms large_lift
#print axioms exclude_return
#print axioms failure_coprime

/-- Inputs for a Euclidean proof of the sampled law. The shift by j
uses U_(i+j) = U_(j+1) U_i modulo U_j. The adjacent step should follow
from U_(j+2) = C U_j modulo U_(j+1) and reciprocity. -/
structure Euclidean (f : ℕ → ℕ → ℤ) (χ : ℤ) : Prop where
  unit : χ^2 = 1
  base : ∀ i, f i 1 = 1
  symm : ∀ i j, 0 < i → 0 < j → i.Coprime j → f i j = f j i
  shift : ∀ i j, 0 < i → 0 < j → f (i+j) j = f (j+1) j * f i j
  adjacent : ∀ j, 0 < j → f (j+2) (j+1) = χ^j * f (j+1) j

variable {f : ℕ → ℕ → ℤ} {χ : ℤ}

theorem Euclidean.adj (h : Euclidean f χ) (j : ℕ) (hj : 0 < j) :
    f (j+1) j = χ^(j*(j-1)/2) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases z : j = 0
    · simp [z,h.base]
    rw [h.adjacent j (by omega),ih (by omega),← pow_add]
    have e : (j+1)*(j+1-1) = 2*j + j*(j-1) := by
      rw [Nat.add_sub_cancel,Nat.mul_sub,Nat.mul_one]
      have := Nat.le_mul_of_pos_right j (by omega : 0 < j)
      rw [add_mul,one_mul]; omega
    rw [e,Nat.add_div_of_dvd_right (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (by decide)]

theorem Euclidean.formula (h : Euclidean f χ) (i j : ℕ) (hi : 0 < i) (hj : 0 < j)
    (co : i.Coprime j) : f i j = χ^((i-1)*(j-1)/2) := by
  suffices H : ∀ s i j : ℕ, i + j = s → 0 < i → 0 < j → i.Coprime j →
      f i j = χ^((i-1)*(j-1)/2) from H _ i j rfl hi hj co
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have step (a b : ℕ) (e : a+b=s) (lt : b < a) (hb : 0 < b) (c : a.Coprime b) :
        f a b = χ^((a-1)*(b-1)/2) := by
      have iv := ih (a-b+b) (by omega) (a-b) b rfl (by omega) hb
        ((Nat.coprime_sub_self_left lt.le).mpr c)
      have sh := h.shift (a-b) b (by omega) hb
      rw [Nat.sub_add_cancel lt.le,h.adj b hb,iv,← pow_add] at sh
      rw [sh, show a-1 = b+(a-b-1) by omega, add_mul,
        Nat.add_div_of_dvd_right (even_iff_two_dvd.mp (Nat.even_mul_pred_self b))]
    intro a b e ha hb c
    rcases lt_trichotomy a b with l|l|l
    · rw [h.symm a b ha hb c, mul_comm (a-1)]
      exact step b a (by omega) l ha c.symm
    · subst b
      simp [(Nat.coprime_self a).mp c,h.base]
    · exact step a b e l hb c

theorem sampled_of_euclidean
    (input : ∀ d : ℕ, 0 < d → ∃ χ : ℤ,
      Euclidean (fun i j => J(T P C d i | (T P C d j).natAbs)) χ) :
    SampleLaw P C := by
  intro d p i j hd hp op pi pj eq
  obtain ⟨x,h⟩ := input d hd
  have hi : 0 < i := Nat.pos_of_ne_zero fun z => pi (by rw [z]; exact dvd_zero _)
  have hj : 0 < j := Nat.pos_of_ne_zero fun z => pj (by rw [z]; exact dvd_zero _)
  rw [h.formula i p hi hp.pos (hp.coprime_iff_not_dvd.mpr pi).symm,
    h.formula j p hj hp.pos (hp.coprime_iff_not_dvd.mpr pj).symm]
  have u := h.unit
  refine ⟨pow_ne_zero _ (fun z => by rw [z] at u; contradiction), ?_⟩
  obtain ⟨b,rfl⟩ := op
  rw [Nat.add_sub_cancel, mul_comm 2, ← mul_assoc, ← mul_assoc,
    Nat.mul_div_cancel _ (by decide : 0<2),Nat.mul_div_cancel _ (by decide : 0<2),pow_mul,pow_mul]
  have reduce (k : ℕ) : x^k = x^(k%2) := by
    calc
      _ = x^(k%2 + 2*(k/2)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,u,one_pow,mul_one]
  rw [reduce (i-1), reduce (j-1),show (i-1)%2=(j-1)%2 by omega]

#print axioms sampled_of_euclidean

private theorem drop_multiple (a b c : ℤ) :
    J(a+b*c | c.natAbs) = J(a | c.natAbs) := by
  apply jacobiSym.mod_left'
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  simp only [add_sub_cancel_left, Int.natCast_natAbs, abs_dvd]
  exact dvd_mul_left _ _

/-- Only ordinary reciprocity and the symbol of the coefficient remain
to obtain the sampled law by Euclidean descent. For positive terms with
4 dividing C, write C = 4c and reduce U_j modulo 4|c|. -/
theorem euclidean_of_symbols (u : χ^2 = 1)
    (recip : ∀ i j : ℕ, 0 < i → 0 < j → i.Coprime j →
      J(U P C i | (U P C j).natAbs) = J(U P C j | (U P C i).natAbs))
    (coeff : ∀ j : ℕ, 0 < j → J(C | (U P C (j+1)).natAbs) = χ^j) :
    Euclidean (fun i j => J(U P C i | (U P C j).natAbs)) χ := by
  refine ⟨u,fun i => by simp [U],recip,?_,?_⟩
  · intro i j hi _
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    change J(U P C (k+1+j) | (U P C j).natAbs) = _
    rw [show k+1+j = k+j+1 by omega,U_shift,drop_multiple,jacobiSym.mul_left,mul_comm]
  · intro j hj
    change J(U P C (j+2) | (U P C (j+1)).natAbs) = _
    rw [U.eq_3,add_comm,drop_multiple,jacobiSym.mul_left,coeff j hj,
      recip j (j+1) hj (by omega) (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right j))]

#print axioms euclidean_of_symbols

/-- Conditional improvement of §1. There is no residual index-prime
correction to the square class at n > 3. -/
theorem failure_square {Q : ℤ} (co : P.gcd Q = 1) (hp : P ≠ 0) (hd : 4*Q < P^2)
    (hq : 4 ∣ Q) (law : SampleLaw P (-Q)) (hn : 3 < n) (fail : ¬Witness P Q n) :
    ∃ y : ℕ, (signedPart P (-Q) n).natAbs = y^2 := by
  have eo := outside co hp hd (dvd_trans (by decide) hq) (by omega) fail
  refine square_of_even ?_ ?_
  · exact Int.natAbs_ne_zero.mpr (fun z => eo.1 (by rw [z]; exact dvd_zero _))
  intro q prime
  by_cases d : q ∣ n
  · rw [Nat.factorization_eq_zero_of_not_dvd
      (mt Int.natCast_dvd.mpr (failure_coprime co hp hd hq law hn fail prime d))]
    exact ⟨0,rfl⟩
  exact eo.2 q prime d

#print axioms failure_square
end FirstPrimes.SplitReturn
