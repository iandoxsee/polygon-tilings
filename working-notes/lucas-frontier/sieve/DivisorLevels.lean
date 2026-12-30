import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Algebra.BigOperators.Intervals

/-! Exact prefix projection and removal of primes.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.DivisorLevels
open ArithmeticFunction Finset

def cut (d t : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ j ∈ Icc 1 t, if d.Coprime j then f j else 0

lemma coprime_sum {m : ℕ} (hm : 0<m) (j : ℕ) :
    (∑ h ∈ m.divisors, if h ∣ j then moebius h else 0) = if m.Coprime j then 1 else 0 := by
  have E : (m.divisors.filter (· ∣ j)) = (m.gcd j).divisors := by
    ext h
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    have := (Nat.gcd_pos_of_pos_left j hm).ne'
    have := hm.ne'
    tauto
  rw [← sum_filter,E,←coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]

lemma multiples {h : ℕ} (hp : 0<h) (t : ℕ) (g : ℕ → ℤ) :
    (∑ i ∈ Icc 1 (t/h), g (h*i)) = ∑ j ∈ Icc 1 t, if h∣j then g j else 0 := by
  rw [←sum_filter]
  apply sum_bij (fun i _ => h*i)
  · intro i hi
    rw [mem_Icc] at hi
    rw [mem_filter,mem_Icc]
    refine ⟨⟨Nat.mul_pos hp hi.1,?_⟩,dvd_mul_right _ _⟩
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp hi.2
  · intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_left hp e
  · intro j hj
    rw [mem_filter,mem_Icc] at hj
    obtain ⟨⟨a,b⟩,i,rfl⟩ := hj
    refine ⟨i,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
    · by_contra! e
      rw [show i=0 by omega,mul_zero] at a
      omega
    · exact (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm];exact b)
  · intro i _; rfl

lemma multiple_cut {h : ℕ} (hp : 0<h) (d t : ℕ) (f : ℕ → ℤ) :
    (∑ j ∈ Icc 1 t, if h∣j then (if d.Coprime j then f j else 0) else 0)
     = if d.Coprime h then cut d (t/h) (fun i => f (h*i)) else 0 := by
  rw [←multiples hp t (fun j => if d.Coprime j then f j else 0)]
  simp only [Nat.coprime_mul_iff_right]
  by_cases a : d.Coprime h
  · rw [if_pos a]
    simp only [and_iff_right a,cut]
  · rw [if_neg a]
    simp [a]

theorem project {m : ℕ} (hm : 0<m) (d t : ℕ) (f : ℕ → ℤ) :
    cut (d*m) t f = ∑ h ∈ m.divisors, if d.Coprime h then
        moebius h * cut d (t/h) (fun i => f (h*i)) else 0 := by
  let g (j : ℕ) := if d.Coprime j then f j else 0
  calc
    _ = ∑ j ∈ Icc 1 t, (∑ h ∈ m.divisors, if h∣j then moebius h else 0) * g j := by
      apply sum_congr rfl
      intro j _
      rw [coprime_sum hm]
      simp only [g,Nat.coprime_mul_iff_left]
      by_cases a : d.Coprime j
      · rw [if_pos a]
        simp only [and_iff_right a]
        split <;> simp
      · simp [a]
    _ = ∑ h ∈ m.divisors, moebius h * ∑ j ∈ Icc 1 t, if h∣j then g j else 0 := by
      simp_rw [sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      apply sum_congr rfl
      intro j _
      by_cases a : h∣j <;> simp [a]
    _ = _ := by
      apply sum_congr rfl
      intro h hh
      unfold g
      rw [multiple_cut (Nat.pos_of_mem_divisors hh) d t f]
      split <;> simp

theorem full {m : ℕ} (hm : 0<m) (t : ℕ) (f : ℕ → ℤ) :
    cut m t f = ∑ h ∈ m.divisors, moebius h * ∑ i ∈ Icc 1 (t/h), f (h*i) := by
  simpa [cut] using project hm 1 t f

theorem remove_prime {q : ℕ} (hq : q.Prime) (d t : ℕ) (f : ℕ → ℤ) :
    cut (d*q) t f = cut d t f -
      (if d.Coprime q then cut d (t/q) (fun j => f (q*j)) else 0) := by
  rw [project hq.pos,hq.divisors]
  simp [hq.ne_one.symm,moebius_apply_prime hq,sub_eq_add_neg]
  split <;> simp

theorem repeat_prime {q d : ℕ} (hq : q.Prime) (hd : q∣d) (e t : ℕ) (f : ℕ → ℤ) :
    cut (d*q^e) t f = cut d t f := by
  induction e with
  | zero => simp
  | succ e ih =>
    have a : ¬(d*q^e).Coprime q := fun b =>
      (hq.coprime_iff_not_dvd.mp b.symm) (dvd_mul_of_dvd_left hd _)
    rw [pow_succ,←mul_assoc,remove_prime hq,if_neg a,sub_zero,ih]
end FirstPrimes.DivisorLevels
