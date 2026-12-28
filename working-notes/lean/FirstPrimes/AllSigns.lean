import FirstPrimes.PowerSigns
import FirstPrimes.DropThree
import FirstPrimes.PrimeSignAudit

/-! Classification at all remaining odd levels after sampling out repeated
primes other than 3. The square of five is retained separately. -/
namespace FirstPrimes.AllSigns
open FirstPrimes.SignAudit Finset

variable {m q d b : ℕ} [Fact q.Prime]

def Top (m q : ℕ) : Prop := q ∣ m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ≤ q
def Reduced (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≠ 3 → ¬p*p ∣ m

theorem largest (hm : 1<m) : ∃ q, Nat.Prime q ∧ Top m q := by
  obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd hm.ne'
  have ne : m.primeFactors.Nonempty := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,h,by omega⟩⟩
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (max'_mem _ ne)
  exact ⟨_,pr,dv,fun r hr dr => le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hr,dr,by omega⟩)⟩

omit [Fact q.Prime] in
theorem lower (o : Odd m) (hp : q.Prime) (dv : q ∣ m) : 3≤q := by
  have := hp.two_le
  rw [Nat.odd_iff] at o
  by_contra! h
  rw [show q=2 by omega] at dv
  omega

theorem no_three (big : 5<m) (o : Odd m) (top : Top m q) (eq : m=d*q)
    (no : ¬3 ∣ m) (sf : Reduced m) (e : ZMod 2) : ¬ SignLaw m d q e := by
  have hp : q.Prime := Fact.out
  have dq := top.1
  have l := lower o hp dq
  have nq : q ≠ 3 := by rintro rfl;contradiction
  by_cases h : d=1
  · subst d
    rw [one_mul] at eq
    subst m
    exact PrimeSignAudit.prime big e
  have pos : 1<d := by
    by_contra! s
    rw [show d=0 by omega,zero_mul] at eq
    omega
  have bound : 7≤q := by
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd h
    have dp : p ∣ m := eq.symm ▸ dvd_mul_of_dvd_left dv q
    have lim := top.2 p pr dp
    have np : p ≠ 3 := by rintro rfl;contradiction
    have lp := lower o pr dp
    have op := pr.eq_two_or_odd.resolve_left (by omega)
    have oq := hp.eq_two_or_odd.resolve_left (by omega)
    by_contra! sm
    have pq : p=q := by omega
    exact sf p pr np (by rw [eq,← pq];exact mul_dvd_mul dv (dvd_refl _))
  exact adjoined o no eq pos bound (fun p pr dv =>
    sf p pr (fun he => no (he ▸ dvd_trans (dvd_mul_right p p) dv)) dv) e

theorem composite (big : 5<m) (o : Odd m) (top : Top m q) (eq : m=d*q)
    (hq : 3<q) (sf : Reduced m) (e : ZMod 2) : ¬ SignLaw m d q e := by
  have hp : q.Prime := Fact.out
  by_cases no : 3 ∣ m
  · obtain ⟨k,rfl⟩ := no
    have ok := (Nat.odd_mul.mp o).2
    have dd : 3 ∣ d := by
      have dd : 3 ∣ d*q := eq ▸ dvd_mul_right _ _
      exact (Nat.prime_three.dvd_mul.mp dd).resolve_right
        (fun h => hq.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h))
    by_cases dk : 3 ∣ k
    · exact paired ok dk top.1 hq dd sf e
    obtain ⟨r,rfl⟩ := dd
    rw [mul_assoc] at eq
    have kr := Nat.eq_of_mul_eq_mul_left (by decide : 0<3) eq
    have dv : q ∣ k := ⟨r,kr.trans (mul_comm _ _)⟩
    have b := Nat.le_of_dvd (by omega : 0<k) dv
    have oq := hp.eq_two_or_odd.resolve_left (by omega)
    by_cases sm : k≤5
    · have : q=5 := by omega
      subst q
      rw [show k=5 by omega] at kr ⊢
      rw [show r=1 by omega]
      exact fifteen e
    exact fun law => no_three (by omega) ok
      ⟨dv,fun p pr dp => top.2 p pr (dvd_mul_of_dvd_right dp _)⟩ kr dk
      (fun p pr ne h => sf p pr ne (dvd_mul_of_dvd_right h _)) e
      (DropThree.reduce (by omega) dk dv ⟨q,kr⟩ law)
  exact no_three big o top eq no sf e

theorem pure (big : 5<m) (o : Odd m) (top : Top m 3)
    (eq : m=d*3^b) (nd : ¬3 ∣ d) (e : ZMod 2) [Fact (Nat.Prime 3)] :
    ¬ SignLaw m d 3 e := by
  have h : d=1 := by
    by_contra ne
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd ne
    have dp : p ∣ m := eq.symm ▸ dvd_mul_of_dvd_left dv _
    have c := le_antisymm (top.2 p pr dp) (lower o pr dp)
    exact nd (c ▸ dv)
  subst d
  rw [one_mul] at eq
  have lb : 2≤b := by
    by_contra! hh
    interval_cases b <;> simp_all
  have no : ¬5 ∣ m := fun dv => (by decide : ¬5≤(3:ℕ)) (top.2 5 (by decide) dv)
  exact PowerSigns.test big o (by rw [eq];exact pow_dvd_pow 3 lb) no
    (fun j => by rw [eq,Nat.coprime_pow_left_iff (by omega),Nat.prime_three.coprime_iff_not_dvd]) e

end FirstPrimes.AllSigns
