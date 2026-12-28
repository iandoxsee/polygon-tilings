import FirstPrimes.LucasTarget
import FirstPrimes.SquareClass

namespace FirstPrimes.TargetFactors
open FirstPrimes.Lucas FirstPrimes.CycloOrder FirstPrimes.LucasTarget Finset

variable {P C : ℤ} {n p : ℕ} {A : ℕ → ℤ}

theorem bound (hn : 0<n) (hp : PrimitiveAt P C p n) :
    n ∣ p-1 ∨ n ∣ p+1 := by
  obtain ⟨pp,hd,d,old⟩ := hp
  letI : Fact p.Prime := ⟨pp⟩
  let K := AlgebraicClosure (ZMod p)
  obtain ⟨a,b,s,t⟩ := roots K P C
  have co := coprime_coefficient pp hd hn d
  have ab : a*b ≠ 0 := by rw [t,neg_ne_zero,Ne,CharP.intCast_eq_zero_iff K p];exact co
  have diff : a-b ≠ 0 := by
    intro eq
    apply hd
    rw [← CharP.intCast_eq_zero_iff K p]
    push_cast
    rw [← s,show (C:K) = -(a*b) by rw [t,neg_neg],sub_eq_zero.mp eq]
    ring
  have dv : (p:ℤ) ∣ U P C (orderOf (a/b)) := by
    have e := pow_orderOf_eq_one (a/b)
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (mul_ne_zero_iff.mp ab).2),
      ← sub_eq_zero,← (binet P C a b s t _).1,mul_eq_zero,or_iff_right diff] at e
    exact (CharP.intCast_eq_zero_iff K p _).mp e
  have u := first_dvd pp co hn d old dv
  exact (frob_bound P C a b s t ab).imp (dvd_trans u) (dvd_trans u)

theorem index_free (hn : 0<n) (hp : PrimitiveAt P C p n) : ¬ p ∣ n := by
  intro d
  have u := hp.1.one_lt
  rcases bound hn hp with g|g
  · have := Nat.le_of_dvd (by omega : 0<p-1) (d.trans g);omega
  · exact hp.1.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp (d.trans g))

theorem hits_last (fac : Factors P C A) (hn : 1<n) (hp : PrimitiveAt P C p n) :
    (p:ℤ) ∣ A n := by
  letI : Fact p.Prime := ⟨hp.1⟩
  have d := hp.2.2.1
  rw [fac n (by omega),← CharP.intCast_eq_zero_iff (ZMod p) p,Int.cast_prod] at d
  by_contra bad
  apply (prod_ne_zero_iff.mpr _ : (∏ i ∈ n.divisors.erase 1, (A i : ZMod p)) ≠ 0) d
  intro i hi z
  have di := (CharP.intCast_eq_zero_iff (ZMod p) p _).mp z
  by_cases eq : i=n
  · exact bad (eq ▸ di)
  obtain ⟨ne,hi⟩ := mem_erase.mp hi
  have dvd := (Nat.mem_divisors.mp hi).1
  have pos := Nat.pos_of_dvd_of_pos dvd (by omega : 0<n)
  have le := Nat.le_of_dvd (by omega : 0<n) dvd
  apply hp.2.2.2 i pos (by omega)
  rw [factor_split fac (by omega : 1 < i)]
  exact dvd_mul_of_dvd_left di _

theorem last_iff (h : Admissible P C) (hn : 1<n) (fac : Factors P C A) :
    OddAt P C p n ↔ p.Prime ∧ ¬ p ∣ n ∧ Odd ((A n).natAbs.factorization p) := by
  have ne := (positive h.pos h.disc (by omega : 0<n)).ne'
  constructor
  · rintro ⟨hp,o⟩
    letI : Fact p.Prime := ⟨hp.1⟩
    have free := index_free (by omega) hp
    refine ⟨hp.1,free,?_⟩
    rw [← multiplicity fac hn ne h.cop (hits_last fac hn hp) free]
    exact (exact_odd hp.1 ne).mp o
  · rintro ⟨pp,free,o⟩
    letI : Fact p.Prime := ⟨pp⟩
    have d : (p:ℤ) ∣ A n :=
      Int.natCast_dvd.mpr (Nat.dvd_of_factorization_pos (by obtain ⟨k,hk⟩ := o;omega))
    obtain ⟨a,b⟩ := primitive fac hn ne h.cop d free
    apply (rank_iff h (by omega)).mpr
    unfold RankForm
    simp only [← Int.natCast_dvd]
    rw [multiplicity fac hn ne h.cop d free]
    exact ⟨pp,a,b,o⟩

theorem cyclotomic_iff (h : Admissible P C) (hn : 1<n) (fac : Factors P C A) :
    (∃ p : ℕ, OddAt P C p n) ↔ ¬ IsSquare (remove (A n).natAbs n) := by
  have ne := (positive h.pos h.disc (by omega : 0<n)).ne'
  rw [factor_split fac hn] at ne
  rw [remove_test (Int.natAbs_pos.mpr (mul_ne_zero_iff.mp ne).1) (by omega)]
  exact exists_congr (fun _ => last_iff h hn fac)

theorem outside_iff (h : Admissible P C) (hn : 1<n) (fac : Factors P C A)
    {m q : ℕ} (hm : m ∣ n) (odd : ¬2 ∣ m) (big : 3 < m)
    (hq : q.Prime) (hq' : q%2 = 1) (hqn : q ∣ n)
    (greatest : ∀ r : ℕ, r.Prime → r%2 = 1 → r ∣ n → r ≤ q) :
    (∃ p : ℕ, OddAt P C p n) ↔ ¬ SquareClass q (A n).natAbs := by
  have ne := (positive h.pos h.disc (by omega : 0<n)).ne'
  rw [factor_split fac hn] at ne
  have nz := Int.natAbs_ne_zero.mpr (mul_ne_zero_iff.mp ne).1
  constructor
  · rintro ⟨r,hr⟩ ⟨y,eq|eq⟩
    · have ho := ((last_iff h hn fac).mp hr).2.2
      rw [eq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at ho
      obtain ⟨u,hu⟩ := ho;omega
    · obtain ⟨pr,nd,ho⟩ := (last_iff h hn fac).mp hr
      have bad : ¬r ∣ q := fun d => nd (d.trans hqn)
      rw [eq] at nz ho
      rw [Nat.factorization_mul hq.ne_zero (mul_ne_zero_iff.mp nz).2,Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd bad,Nat.factorization_pow,Finsupp.smul_apply,
        smul_eq_mul] at ho
      obtain ⟨u,hu⟩ := ho;omega
  · intro no
    obtain ⟨r,k,pr,neq,d,nd⟩ := outside_prime hq _ no
    letI : Fact r.Prime := ⟨pr⟩
    have hit := Int.natCast_dvd.mpr (dvd_trans (dvd_pow_self r (by omega : 2*k+1 ≠ 0)) d)
    obtain ⟨hd,rk,mul⟩ := outside_largest fac hn h.pos h.disc h.cop hit hm odd big hq hq' hqn greatest neq
    refine ⟨r,(rank_iff h (by omega)).mpr ⟨pr,by rwa [← Int.natCast_dvd],
      fun j => by rw [← Int.natCast_dvd];exact rk j,?_⟩⟩
    rw [mul]
    rw [pr.pow_dvd_iff_le_factorization nz] at d nd
    exact ⟨k,by omega⟩

end FirstPrimes.TargetFactors
