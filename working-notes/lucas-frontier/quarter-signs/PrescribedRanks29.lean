import Prescribe29
import FiniteSimple28

namespace Granville.Permutation29
open LayerPrimitive Audit28 Finset FiniteLucas

variable {P Q S : ℤ} {n p : ℕ}

/-- Depth e+1, with a prescribed leading unit 1. -/
def jet (P S : ℤ) (n p e : ℕ) : Prop :=
  (p:ℤ)^(e+2) ∣ U P S n - (p:ℤ)^(e+1)

lemma exact_jet {e : ℕ} (pr : Nat.Prime p) (h : jet P S n p e) :
    (p:ℤ)^(e+1) ∣ U P S n ∧ ¬(p:ℤ)^(e+2) ∣ U P S n := by
  unfold jet at h
  constructor
  · have u := dvd_trans (pow_dvd_pow (p:ℤ) (show e+1 ≤ e+2 by omega)) h
    simpa using dvd_add u (dvd_refl ((p:ℤ)^(e+1)))
  intro u
  have v := dvd_sub u h
  rw [sub_sub_cancel, ← intpow,Int.natAbs_pow,Int.natAbs_natCast] at v
  exact Nat.not_dvd_of_pos_of_lt (Nat.pow_pos pr.pos)
    (Nat.pow_lt_pow_right pr.one_lt (by omega)) v

lemma only_rank (hp : Admissible P Q) (pr : LayerPrimitive.Prime p)
    {j : ℕ} (hn : 12<n) (hj : 12<j)
    (i : p ∣ payload P Q n) (k : p ∣ payload P Q j) : n=j := by
  have a := (prime_profile hp hn pr i).2.1
  have b := (prime_profile hp hj pr k).2.1
  exact Nat.dvd_antisymm ((a j).mp ((b j).mpr (dvd_refl _)))
    ((b n).mp ((a n).mpr (dvd_refl _)))

/-- Choose the local coefficient class before choosing the index where
it is to be tested. There is at most one relevant first rank. -/
theorem local_class (hp : Admissible P Q) (pr : Nat.Prime p) (e : ℕ) :
    ∃ x : ℤ, (p:ℤ) ∣ x ∧
      ∀ j, 12<j → p ∣ payload P Q j → jet P (Q+P^2*x) j p e := by
  by_cases h : ∃ j, 12<j ∧ p ∣ payload P Q j
  · obtain ⟨n,hn,hit⟩ := h
    have w : IsCoprime (p:ℤ) (P^2) := (first_coprime hp hn hit).pow_right
    obtain ⟨S,_,_,⟨x,s⟩,z,u⟩ := prescribe hp hn hit w (sq_pos_of_ne_zero hp.1)
      (dvd_pow_self P (by decide : 2 ≠ 0)) (e+1) ((p:ℤ)^e) 0
    refine ⟨p*x,dvd_mul_right _ _,?_⟩
    intro j hj hjp
    rw [← only_rank hp (Nat.prime_def.mp pr) hn hj hit hjp,
      show Q+P^2*((p:ℤ)*x)=S by linarith]
    exact ⟨z,by rw [u]; ring⟩
  exact ⟨0,dvd_zero _,fun j hj hjp => False.elim (h ⟨j,hj,hjp⟩)⟩

def modulus (A : Finset ℕ) (e : ℕ → ℕ) : ℤ :=
  ∏ p ∈ A, (p:ℤ)^(e p+2)

lemma combine (A : Finset ℕ) (e : ℕ → ℕ) (x : ℕ → ℤ)
    (pr : ∀ p ∈ A, Nat.Prime p) :
    ∃ a : ℤ, ∀ p ∈ A, (p:ℤ)^(e p+2) ∣ a-x p := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert p A h ih =>
    have r := pr p (mem_insert_self ..)
    have rest := fun q hq => pr q (mem_insert_of_mem hq)
    obtain ⟨a,ha⟩ := ih rest
    have cp : IsCoprime ((p:ℤ)^(e p+2)) (modulus A e) := by
      apply IsCoprime.prod_right
      intro q hq
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_pow,Int.natAbs_pow,
        Int.natAbs_natCast,Int.natAbs_natCast]
      exact Nat.coprime_pow_primes _ _ r (rest q hq) (fun w => h (w.symm ▸ hq))
    obtain ⟨u,v,uv⟩ := cp
    refine ⟨a + v*modulus A e*(x p-a),?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl|h'
    · refine ⟨u*(a-x q),?_⟩
      linear_combination (x q-a)*uv
    · have d : (q:ℤ)^(e q+2) ∣ modulus A e :=
        dvd_prod_of_mem (fun i : ℕ => (i:ℤ)^(e i+2)) h'
      rw [add_sub_right_comm]
      exact dvd_add (ha q h') (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _)

/-- A single progression of Q controls all requested prime depths at all
indices > 12. The shift parameter e specifies multiplicity e(p)+1. -/
theorem progression (hp : Admissible P Q) (A : Finset ℕ)
    (pr : ∀ p ∈ A, Nat.Prime p) (e : ℕ → ℕ) :
    ∃ a : ℤ, ∀ z : ℤ, let S := Q + P^2 * (a + modulus A e * z)
    ∀ p ∈ A, (p:ℤ) ∣ S-Q ∧
      ∀ n, 12<n → p ∣ payload P Q n → jet P S n p (e p) := by
  choose! x hx j using fun p h => local_class hp (pr p h) (e p)
  obtain ⟨a,ha⟩ := combine A e x pr
  refine ⟨a,?_⟩
  intro z S p h
  have d : (p:ℤ)^(e p+2) ∣ modulus A e :=
    dvd_prod_of_mem (fun i : ℕ => (i:ℤ)^(e i+2)) h
  have q : (p:ℤ)^(e p+2) ∣ S - (Q + P^2*x p) := by
    rw [show S-(Q+P^2*x p) = P^2*((a-x p)+modulus A e*z) by unfold S; ring]
    exact dvd_mul_of_dvd_right (dvd_add (ha p h) (dvd_mul_of_dvd_left d _)) _
  constructor
  · have w := dvd_trans (dvd_pow_self (p:ℤ) (by omega : e p+2≠0)) q
    have b := dvd_add w (dvd_mul_of_dvd_right (hx p h) (P^2))
    convert b using 1
    ring
  intro n hn hit
  have g := congr_Q P (Q+P^2*x p) S (p:=p^(e p+2)) (by rw [Nat.cast_pow]; exact q) n
  rw [Nat.cast_pow] at g
  have b := dvd_add g (j p h n hn hit)
  rw [sub_add_sub_cancel] at b
  exact b

#print axioms progression
end Granville.Permutation29
