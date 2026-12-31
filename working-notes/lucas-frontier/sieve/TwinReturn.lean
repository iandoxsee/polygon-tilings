import FirstPrimes.Primitive.SampleSigns

/-! No odd prime of the index can divide both factors of a decomposition of
the final cyclotomic part above index three. This holds for either sign of
the discriminant. Adapted from the private old_or_large lemma and the
lifting step of exclude_return in FirstPrimes.Primitive.SplitReturn.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.TwinReturn
open Lucas CycloOrder CyclotomicValuation SplitReturn TargetEquivalence
variable {P C Q : ℤ} {A : ℕ → ℤ} {m n p a b : ℕ}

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

private theorem once_at_multiple (fac : Factors P C A)
    (nz : ∀ j, 0 < j → U P C j ≠ 0) (cop : IsCoprime P C)
    (hp : p.Prime) (op : Odd p) (hm : 0 < m) (big : 3 < m*p)
    (hit : (p:ℤ) ∣ A (m*p)) : ¬ (p:ℤ)^2 ∣ A (m*p) := by
  haveI : Fact p.Prime := ⟨hp⟩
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
  exact fun h =>
    old.elim (fun d => lift_once hp d unitV (h.trans (cofactor fac hn un rfl lt)))
      (fun g => large_lift hp g ds unitV (h.trans (cofactor fac hn un rfl lt)))

/-- Each odd index prime has valuation at most one in the final factor.
In particular this also handles 3 and repeated prime factors of n. -/
theorem once (co : P.gcd Q = 1) (hn : 3 < n)
    (nz : ∀ j, 0 < j → W P Q j ≠ 0)
    (hp : p.Prime) (op : Odd p) (pn : p ∣ n) :
    ¬ p^2 ∣ (signedPart P (-Q) n).natAbs := by
  have cp := (Int.isCoprime_iff_gcd_eq_one.mpr co).neg_right
  have non : ∀ j, 0 < j → U P (-Q) j ≠ 0 := by
    intro j hj
    rw [← minus]
    exact nz j hj
  obtain ⟨m,em⟩ := pn
  rw [mul_comm] at em
  subst n
  have hm := Nat.pos_of_dvd_of_pos (dvd_mul_right m p) (by omega : 0 < m*p)
  rw [← Int.natCast_dvd, Nat.cast_pow]
  intro bad
  have hit := (dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)).trans bad
  exact once_at_multiple (signed_factors cp non) non cp hp op hm hn hit bad

/-- To prove coprimality of the two absolute norms only primes away from
the index need checking when the product is odd. -/
theorem coprime (co : P.gcd Q = 1) (hn : 3 < n)
    (nz : ∀ j, 0 < j → W P Q j ≠ 0)
    (split : (signedPart P (-Q) n).natAbs = a*b)
    (odd : ¬2 ∣ a*b)
    (away : ∀ p : ℕ, p.Prime → ¬ p ∣ n → p ∣ a → ¬ p ∣ b) :
    Nat.Coprime a b := by
  apply Nat.coprime_of_dvd
  intro p pr pa pb
  by_cases pn : p ∣ n
  · have op : Odd p := pr.odd_of_ne_two (fun h => odd (dvd_mul_of_dvd_left (h ▸ pa) _))
    apply once co hn nz pr op pn
    rw [split,sq]
    exact mul_dvd_mul pa pb
  · exact away p pr pn pa pb

/-- With c even we detect nonsquareness of 2 at primes (3 or 5 mod 8).
With c odd we detect nonsquareness of -1 (3 or 7 mod 8). -/
def Detect (c n : ℕ) : Prop :=
  n%8=3 ∨ (c%2=0 ∧ n%8=5) ∨ (c%2=1 ∧ n%8=7)

private def Kernel (c n : ℕ) : Prop :=
  n%8=1 ∨ (c%2=0 ∧ n%8=7) ∨ (c%2=1 ∧ n%8=5)

variable {c : ℕ}

private theorem kernel_mul (x y : ℕ) (a : Kernel c x) (b : Kernel c y) : Kernel c (x*y) := by
  unfold Kernel at *
  rw [Nat.mul_mod]
  rcases a with a|⟨_,a⟩|⟨_,a⟩ <;> rcases b with b|⟨_,b⟩|⟨_,b⟩ <;> rw [a,b] <;> omega

private theorem kernel_power {x : ℕ} (h : Kernel c x) (k : ℕ) : Kernel c (x^k) := by
  induction k with
  | zero => rw [pow_zero]; exact Or.inl rfl
  | succ k ih => rw [pow_succ]; exact kernel_mul _ _ ih h

private theorem odd_factor (ha : Detect c a) :
    ∃ p : ℕ, p.Prime ∧ Detect c p ∧ p ∣ a ∧ Odd (a.factorization p) := by
  by_contra! bad
  unfold Detect at ha
  have an : a ≠ 0 := by omega
  have eq : (∏ p ∈ a.primeFactors, p ^ a.factorization p) = a := by
    simpa [Finsupp.prod] using Nat.factorization_prod_pow_eq_self an
  suffices h : Kernel c (∏ p ∈ a.primeFactors, p ^ a.factorization p) by
    rw [eq] at h
    unfold Kernel at h
    omega
  apply Finset.prod_induction _ (Kernel c) kernel_mul (Or.inl rfl)
  intro p hp
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
  have po := pr.eq_two_or_odd.resolve_left fun h => (by omega : ¬ 2 ∣ a) (h ▸ d)
  by_cases hl : Kernel c p
  · exact kernel_power hl _
  have pd : Detect c p := by unfold Kernel at hl; unfold Detect; omega
  have ev : Even (a.factorization p) := Nat.not_odd_iff_even.mp (bad p pr pd d)
  obtain ⟨k,e⟩ := ev
  rw [e, ← two_mul, pow_mul]
  apply kernel_power
  unfold Kernel
  rw [sq, Nat.mul_mod]
  left
  rcases pd with h|⟨_,h⟩|⟨_,h⟩ <;> rw [h]

def Qualifies (c : ℕ) (P Q : ℤ) (n p : ℕ) : Prop :=
  p.Prime ∧ Detect c p ∧ ¬ p ∣ (P^2-4*Q).natAbs ∧
    (∀ j : ℕ, p ∣ (W P Q j).natAbs ↔ n ∣ j) ∧
    Odd ((W P Q n).natAbs.factorization p)

def LargestOdd (n p : ℕ) : Prop :=
  p ∣ n ∧ ∀ q : ℕ, q.Prime → q%2 = 1 → q ∣ n → q ≤ p

private def Candidate (c : ℕ) (P Q : ℤ) (n p : ℕ) : Prop :=
  p.Prime ∧ Detect c p ∧ p ∣ (W P Q n).natAbs ∧ (LargestOdd n p ∨ Qualifies c P Q n p)

private theorem extract (co : P.gcd Q = 1) (hn : 3 < n)
    (nz : ∀ j, 0 < j → W P Q j ≠ 0)
    (split : (signedPart P (-Q) n).natAbs = a*b)
    (cop : Nat.Coprime a b) (ha : Detect c a) (hb : Detect c b) :
    ∃ p, Candidate c P Q n p ∧ p ∣ a ∧ ¬ p ∣ b := by
  obtain ⟨p,pr,pd,pa,op⟩ := odd_factor ha
  haveI : Fact p.Prime := ⟨pr⟩
  have cp := (Int.isCoprime_iff_gcd_eq_one.mpr co).neg_right
  have non : ∀ j, 0 < j → U P (-Q) j ≠ 0 := by
    intro j hj
    rw [← minus]
    exact nz j hj
  have f : Factors P (-Q) (signedPart P (-Q)) := signed_factors cp non
  have un := non n (by omega)
  have hi : 1 < n := by omega
  have pb : ¬p ∣ b := fun h => pr.not_dvd_one (cop ▸ Nat.dvd_gcd pa h)
  have hit : (p:ℤ) ∣ signedPart P (-Q) n := by
    rw [Int.natCast_dvd,split]; exact dvd_mul_of_dvd_left pa _
  refine ⟨p,⟨pr,pd,?_,?_⟩,pa,pb⟩
  · rw [minus, ← Int.natCast_dvd, factor_split f hi]
    exact dvd_mul_of_dvd_left hit _
  by_cases pn : p ∣ n
  · exact .inl ⟨pn, fun _ h o d => largest f hi un cp hit
      (by unfold Detect at pd; omega) h o d⟩
  obtain ⟨d,r⟩ := primitive f hi un cp hit pn
  refine .inr ⟨pr,pd,?_,?_,?_⟩
  · rw [← Int.natCast_dvd, sub_eq_add_neg, ← mul_neg]; exact d
  · intro j
    rw [minus, ← Int.natCast_dvd]
    exact r j
  · have an : a ≠ 0 := by unfold Detect at ha; omega
    have bn : b ≠ 0 := by unfold Detect at hb; omega
    rw [minus,multiplicity f hi un cp hit pn,split,Nat.factorization_mul an bn,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd pb,add_zero]
    exact op

private theorem candidates (co : P.gcd Q = 1) (hn : 3 < n)
    (nz : ∀ j, 0 < j → W P Q j ≠ 0)
    (split : (signedPart P (-Q) n).natAbs = a*b)
    (away : ∀ p : ℕ, p.Prime → ¬ p ∣ n → p ∣ a → ¬ p ∣ b)
    (ha : Detect c a) (hb : Detect c b) :
    ∃ p q, p ≠ q ∧ Candidate c P Q n p ∧ Candidate c P Q n q := by
  have od : ¬ 2 ∣ a*b := by
    intro d
    unfold Detect at ha hb
    rcases Nat.prime_two.dvd_mul.mp d with h | h <;> omega
  have cop := coprime co hn nz split od away
  obtain ⟨p,hp,_,no⟩ := extract co hn nz split cop ha hb
  obtain ⟨q,hq,qb,_⟩ := extract co hn nz (split.trans (mul_comm a b)) cop.symm hb ha
  exact ⟨p,q,fun eq => no (eq ▸ qb),hp,hq⟩

/-- Two norms in the indicated classes produce a witness in those classes. -/
theorem one (co : P.gcd Q = 1) (hn : 3 < n)
    (nz : ∀ j, 0 < j → W P Q j ≠ 0)
    (split : (signedPart P (-Q) n).natAbs = a*b)
    (away : ∀ p : ℕ, p.Prime → ¬ p ∣ n → p ∣ a → ¬ p ∣ b)
    (ha : Detect c a) (hb : Detect c b) :
    ∃ p, Qualifies c P Q n p := by
  obtain ⟨p,q,ne,⟨pp,pd,_,hp⟩,qp,qd,_,hq⟩ :=
    candidates co hn nz split away ha hb
  rcases hp with hp|ok
  · rcases hq with hq|ok
    · unfold Detect at pd qd
      exact (ne (le_antisymm (hq.2 p pp (by omega) hp.1)
        (hp.2 q qp (by omega) hq.1))).elim
    · exact ⟨q,ok⟩
  · exact ⟨p,ok⟩

/-- The only possible index prime cannot absorb either candidate when
its residue class is wrong or it does not divide the term. -/
theorem two (co : P.gcd Q = 1) (hn : 3 < n)
    (nz : ∀ j, 0 < j → W P Q j ≠ 0)
    (split : (signedPart P (-Q) n).natAbs = a*b)
    (away : ∀ p : ℕ, p.Prime → ¬ p ∣ n → p ∣ a → ¬ p ∣ b)
    (ha : Detect c a) (hb : Detect c b)
    (extra : ∀ p : ℕ, p.Prime → LargestOdd n p → ¬ Detect c p ∨ ¬ p ∣ (W P Q n).natAbs) :
    ∃ p q, p ≠ q ∧ Qualifies c P Q n p ∧ Qualifies c P Q n q := by
  obtain ⟨p,q,ne,hp,hq⟩ := candidates co hn nz split away ha hb
  have both (l : ℕ) (h : Candidate c P Q n l) : Qualifies c P Q n l := by
    obtain ⟨pr,ld,d,hl⟩ := h
    exact hl.resolve_left (fun g => (extra l pr g).elim (· ld) (· d))
  exact ⟨p,q,ne,both p hp,both q hq⟩

#print axioms one

/-- In both coefficient families |Q| > 1 gives nonvanishing directly. -/
theorem nonvanishing (co : P.gcd Q = 1) (hq : 1 < Q.natAbs) :
    ∀ j, 0 < j → W P Q j ≠ 0 := by
  rintro (_|k) pos bad
  · omega
  rw [minus] at bad
  have d := Int.modEq_iff_dvd.mp (U_power P (-Q) k)
  rw [bad,sub_zero] at d
  have g : IsCoprime (P^k) (-Q) := (Int.isCoprime_iff_gcd_eq_one.mpr co).neg_right.pow_left
  have h := Int.isUnit_iff.mp (g.symm.isUnit_of_dvd d)
  omega

#print axioms nonvanishing
#print axioms two
#print axioms once
#print axioms coprime
end FirstPrimes.TwinReturn
