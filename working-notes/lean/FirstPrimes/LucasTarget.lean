import FirstPrimes.CycloOrder
import FirstPrimes.FibProducts

/-! Specification audit. The target is a proposition. None of these declarations
asserts it without proof. The index is an ordinary natural number, not a
factorization, and neither an auxiliary level nor a sign test appears in it. -/
namespace FirstPrimes.LucasTarget
open FirstPrimes.Lucas FirstPrimes.CycloOrder Finset

structure Admissible (P C : ℤ) : Prop where
  pos : 0 < P
  cop : IsCoprime P C
  oddP : Odd P
  oddC : Odd C
  disc : 0 < P^2 + 4*C

def Target : Prop := ∀ P C : ℤ, Admissible P C →
  ∀ n : ℕ, 13 ≤ n → ∃ p : ℕ, OddAt P C p n

/-- The form using an explicit exponent and the first positive index.
The condition on j includes j=0, where both sides hold. -/
def RankForm (P C : ℤ) (p n : ℕ) : Prop :=
  p.Prime ∧ ¬ p ∣ (P^2+4*C).natAbs ∧
  (∀ j : ℕ, p ∣ (U P C j).natAbs ↔ n ∣ j) ∧
  Odd ((U P C n).natAbs.factorization p)

variable {P C : ℤ} {p n : ℕ}

theorem exact_odd {x : ℤ} (hp : p.Prime) (hx : x ≠ 0) :
    (∃ k : ℕ, (p:ℤ)^(2*k+1) ∣ x ∧ ¬ (p:ℤ)^(2*k+2) ∣ x) ↔
      Odd (x.natAbs.factorization p) := by
  simp only [← Nat.cast_pow,Int.natCast_dvd,hp.pow_dvd_iff_le_factorization
    (Int.natAbs_ne_zero.mpr hx)]
  constructor
  · rintro ⟨k,h,g⟩
    exact ⟨k,by omega⟩
  · rintro ⟨k,h⟩
    exact ⟨k,by omega,by omega⟩

theorem rank_iff (h : Admissible P C) (hn : 0<n) :
    OddAt P C p n ↔ RankForm P C p n := by
  have ne := (positive h.pos h.disc hn).ne'
  unfold RankForm
  simp only [← Int.natCast_dvd]
  constructor
  · rintro ⟨⟨hp,hd,d,old⟩,odd⟩
    refine ⟨hp,hd,fun j => ⟨first_dvd hp (coprime_coefficient hp hd hn d) hn d old,?_⟩,
      (exact_odd hp ne).mp odd⟩
    exact fun hj => d.trans (U_dvd_of_index_dvd _ _ hj)
  · rintro ⟨hp,hd,r,o⟩
    exact ⟨⟨hp,hd,(r _).mpr dvd_rfl,fun i hi lt d =>
      lt.not_ge (Nat.le_of_dvd hi ((r i).mp d))⟩,(exact_odd hp ne).mpr o⟩

theorem non_square (x : ℕ) :
    ¬ IsSquare x ↔ ∃ p : ℕ, p.Prime ∧ Odd (x.factorization p) := by
  constructor
  · intro h
    by_contra! he
    have ev (p : ℕ) : Even (x.factorization p) := by
      by_cases hp : p.Prime
      · exact not_not.mp (fun g => he p hp (Nat.not_even_iff_odd.mp g))
      · simp [Nat.factorization_eq_zero_of_not_prime x hp]
    have nx : x ≠ 0 := by intro e;exact h ⟨0,by rw [e,zero_mul]⟩
    apply h
    refine ⟨∏ p ∈ x.factorization.support, p^(x.factorization p/2),?_⟩
    rw [← sq,← prod_pow]
    apply Eq.trans (Nat.factorization_prod_pow_eq_self nx).symm
    apply prod_congr rfl
    intro p _
    obtain ⟨a,ha⟩ := ev p
    rw [← pow_mul,show x.factorization p / 2 * 2 = x.factorization p by omega]
  · rintro ⟨p,_,hp⟩ ⟨z,rfl⟩
    rw [← sq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hp
    obtain ⟨k,hk⟩ := hp
    omega

/-- Maximal divisor of x coprime to b for positive x,b. The exponent x
is a convenient mathematical bound. The test script uses repeated gcd. -/
def remove (x b : ℕ) := x / x.gcd (b^x)

theorem remove_valuation {x b : ℕ} (hx : 0<x) (hb : 0<b) (hp : p.Prime) :
    (remove x b).factorization p = if p ∣ b then 0 else x.factorization p := by
  rw [remove,Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
    Nat.factorization_gcd hx.ne' (pow_pos hb _).ne',Finsupp.inf_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  split
  next d =>
    have r := Nat.le_mul_of_pos_right x (hp.factorization_pos_of_dvd hb.ne' d)
    have a := Nat.factorization_lt p hx.ne'
    rw [inf_eq_left.mpr (le_trans a.le r),Nat.sub_self]
  next d => simp [Nat.factorization_eq_zero_of_not_dvd d]

theorem remove_test {x b : ℕ} (hx : 0<x) (hb : 0<b) :
    ¬ IsSquare (remove x b) ↔
      ∃ p : ℕ, p.Prime ∧ ¬ p ∣ b ∧ Odd (x.factorization p) := by
  rw [non_square]
  apply exists_congr
  intro q
  apply and_congr_right
  intro hq
  rw [remove_valuation hx hb hq]
  by_cases d : q ∣ b <;> simp [d]

def mask (P C : ℤ) (s : Finset ℕ) :=
  (P^2+4*C).natAbs * ∏ i ∈ s, (U P C i).natAbs

def Test (P C : ℤ) (n : ℕ) (s : Finset ℕ) :=
  ¬ IsSquare (remove (U P C n).natAbs (mask P C s))

def maximal (n : ℕ) := n.primeFactors.image (fun q => n/q)

theorem avoid_prod (hp : p.Prime) (s : Finset ℕ) (a : ℕ → ℕ) :
    (¬ p ∣ ∏ i ∈ s, a i) ↔ ∀ i ∈ s, ¬ p ∣ a i := by
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert i s h ih => simp [prod_insert h,hp.dvd_mul,not_or,ih]

theorem test_spec (h : Admissible P C) (hn : 0<n) (s : Finset ℕ)
    (pos : ∀ i ∈ s, 0 < i) :
    Test P C n s ↔ ∃ p : ℕ, p.Prime ∧ ¬ (p:ℤ) ∣ P^2+4*C ∧
      (∀ i ∈ s, ¬ (p:ℤ) ∣ U P C i) ∧ Odd ((U P C n).natAbs.factorization p) := by
  have pm : 0 < mask P C s := mul_pos (Int.natAbs_pos.mpr h.disc.ne')
    (prod_pos fun i hi => Int.natAbs_pos.mpr (positive h.pos h.disc (pos i hi)).ne')
  rw [Test,remove_test (Int.natAbs_pos.mpr (positive h.pos h.disc hn).ne') pm]
  apply exists_congr
  intro q
  apply and_congr_right
  intro hq
  rw [mask,hq.dvd_mul,not_or,avoid_prod hq, and_assoc]
  simp only [Int.natCast_dvd]

theorem test_iff (h : Admissible P C) (hn : 0<n) :
    (∃ p : ℕ, OddAt P C p n) ↔ Test P C n (Ico 1 n) := by
  rw [test_spec h hn _ (fun _ hi => (mem_Ico.mp hi).1)]
  apply exists_congr
  intro q
  have ne := (positive h.pos h.disc hn).ne'
  constructor
  · rintro ⟨⟨hq,hd,_,old⟩,odd⟩
    exact ⟨hq,hd,fun i hi => old i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2,
      (exact_odd hq ne).mp odd⟩
  · rintro ⟨hq,hd,old,odd⟩
    have dq := Nat.dvd_of_factorization_pos (show (U P C n).natAbs.factorization q ≠ 0 by
      obtain ⟨w,hw⟩ := odd;omega)
    exact ⟨⟨hq,hd,Int.natCast_dvd.mpr dq,fun i hi lt => old i (mem_Ico.mpr ⟨hi,lt⟩)⟩,
      (exact_odd hq ne).mpr odd⟩

theorem in_range (hn : 0<n) : maximal n ⊆ Ico 1 n := by
  intro i hi
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
  obtain ⟨qp,d,_⟩ := Nat.mem_primeFactors.mp hq
  exact mem_Ico.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn d) qp.pos,Nat.div_lt_self hn qp.one_lt⟩

theorem compress (hn : 0<n) (hp : p.Prime) (hd : ¬ (p:ℤ) ∣ P^2+4*C)
    (du : (p:ℤ) ∣ U P C n) :
    (∀ i ∈ Ico 1 n, ¬ (p:ℤ) ∣ U P C i) ↔
     ∀ i ∈ maximal n, ¬ (p:ℤ) ∣ U P C i := by
  refine ⟨fun h i hi => h i (in_range hn hi),?_⟩
  intro g j hj dj
  have e : ∃ i, 0 < i ∧ (p:ℤ) ∣ U P C i := ⟨j,(mem_Ico.mp hj).1,dj⟩
  let r := Nat.find e
  have hr : 0<r ∧ (p:ℤ) ∣ U P C r := Nat.find_spec e
  have lt : r<n := lt_of_le_of_lt (Nat.find_min' e ⟨(mem_Ico.mp hj).1,dj⟩) (mem_Ico.mp hj).2
  have d := first_dvd hp (coprime_coefficient hp hd hn du) hr.1 hr.2
    (fun i hi il di => Nat.find_min e il ⟨hi,di⟩) du
  have e1 := Nat.mul_div_cancel' d
  obtain ⟨q,qp,dq⟩ := Nat.exists_prime_and_dvd (show n/r ≠ 1 by
    intro he;rw [he,mul_one] at e1;omega)
  have dqn := dvd_trans dq (Nat.div_dvd_of_dvd d)
  have v : r ∣ n/q := (Nat.dvd_div_iff_mul_dvd dqn).mpr
    (by rw [mul_comm];exact (Nat.dvd_div_iff_mul_dvd d).mp dq)
  exact g (n/q) (mem_image.mpr ⟨q,Nat.mem_primeFactors.mpr ⟨qp,dqn,hn.ne'⟩,rfl⟩)
    (hr.2.trans (U_dvd_of_index_dvd _ _ v))

theorem maximal_iff (h : Admissible P C) (hn : 0<n) :
    (∃ p : ℕ, OddAt P C p n) ↔ Test P C n (maximal n) := by
  rw [test_iff h hn,test_spec h hn _ (fun _ hi => (mem_Ico.mp hi).1),
    test_spec h hn _ (fun _ hi => (mem_Ico.mp (in_range hn hi)).1)]
  apply exists_congr
  intro q
  apply and_congr_right
  intro hq
  apply and_congr_right
  intro hd
  rw [and_comm, and_comm (a:=(∀ i ∈ maximal n, ¬ (q:ℤ) ∣ U P C i))]
  apply and_congr_right
  intro odd
  exact compress hn hq hd (Int.natCast_dvd.mpr (Nat.dvd_of_factorization_pos (by
    obtain ⟨w,hw⟩ := odd;omega)))

end FirstPrimes.LucasTarget
