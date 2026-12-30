import CorrectionCompare

/-! The cases of a single distinguished prime factor.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
open Finset
variable {K : Type*} [Field K] [CharP K 2] {N M A S L R q : ℕ} {u : ℕ → ℕ → ℕ}

theorem squarefreeChange (hu : ValidInverse N u) (good : Good N 1)
    (an : N=q*S) (ca : q.Coprime S) (hs : 0<S)
    (prime : q.Prime) (large : 5≤q) (odd : Odd q) (dv : M ∣ S) :
    ¬ Meets N M (D K N u) 0 := by
  intro hit
  have hd := one_dvd q
  have eq := sameLocal hu hit good an an (dvd_refl S) hd hd (by simpa using dv)
    ca ca prime.one_lt prime.one_lt hs (Nat.coprime_one_right q)
    (Nat.coprime_two_right.mpr odd) Nat.modEq_one
  have hq : q ∈ N.divisors := by
    rw [an]
    exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,mul_ne_zero prime.ne_zero hs.ne'⟩
  have ev (z : ℕ) :
      (∑ h ∈ N.divisors, localBit K 1 q z h) = W K q (z%q) := by
    rw [sum_eq_single_of_mem q hq]
    · simp [localBit]
    intro h _ ne
    by_cases hh : h ∣ q
    · have h1 := ((Nat.dvd_prime prime).mp hh).resolve_right ne
      simp [localBit,h1,W,Nat.mod_one]
    simp [localBit,hh]
  rw [ev,ev,Nat.mod_eq_of_lt (by omega : 1<q), Nat.mod_eq_of_lt (by omega : 2<q)] at eq
  unfold W at eq
  rw [min_eq_left (by omega),min_eq_left (by omega),Nat.cast_one,
    show (↑(2:ℕ) : K)=0 from CharP.cast_eq_zero K 2] at eq
  exact one_ne_zero eq

theorem singleChange (hu : ValidInverse N u) (good : Good N L)
    (an : N=L*R*q*S) (ca : (L*R*q).Coprime S) (hs : 0<S)
    (ho : Odd N) (hl : 2<L) (rd : R ∣ L) (rp : 0<R)
    (prime : q.Prime) (cq : q.Coprime (L*R)) (dv : M ∣ L*R*S) :
    ¬ Meets N M (D K N u) 0 := by
  intro hit
  have bn : N=L*R*(q*S) := by rw [an]; ring
  have cb : (L*R).Coprime (q*S) :=
    Nat.coprime_mul_iff_right.mpr ⟨cq.symm, (Nat.coprime_mul_iff_left.mp ca).1⟩
  have bg : 1<L*R := lt_of_lt_of_le (by omega : 1<L)
    (Nat.le_of_dvd (Nat.mul_pos (by omega) rp) (dvd_mul_right _ _))
  have bz : 1<L*q := lt_of_lt_of_le (by omega : 1<L)
    (Nat.le_of_dvd (Nat.mul_pos (by omega) prime.pos) (dvd_mul_right _ _))
  have hq : L*q ∈ N.divisors := Nat.mem_divisors.mpr
    ⟨by rw [an]; exact (Nat.mul_dvd_mul_right (dvd_mul_right L R) q).trans (dvd_mul_right _ _),ho.pos.ne'⟩
  have cz : (L*q).Coprime (1+L*q) := (Nat.coprime_add_self_right).mpr (by simp)
  have za : (L*R*q).Coprime (1+L*q) :=
    Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_mul_iff_left.mpr ⟨cz.of_dvd_left (dvd_mul_right _ _),
        cz.of_dvd_left (rd.trans (dvd_mul_right _ _))⟩,cz.of_dvd_left (dvd_mul_left _ _)⟩
  have eq := sameLocal hu hit good an bn (dvd_mul_left S q) (dvd_mul_right _ _) (dvd_refl _) dv
    ca cb (lt_of_lt_of_le bg (Nat.le_of_dvd (Nat.mul_pos (by omega) prime.pos) (dvd_mul_right _ _))) bg hs
    za (za.of_dvd_left (dvd_mul_right _ _)) Nat.ModEq.rfl
  have diff := CharTwo.add_eq_zero.mpr eq
  rw [← sum_add_distrib,sum_eq_single_of_mem (L*q) hq] at diff
  · have nh : ¬ L*q ∣ L*R := fun h => prime.coprime_iff_not_dvd.mp cq ((dvd_mul_left _ _).trans h)
    have hw : W K (L*q) ((1+L*q)%(L*q)) = 1 := by
      rw [Nat.add_mod_right,Nat.mod_eq_of_lt bz]
      unfold W
      rw [min_eq_left (by omega),Nat.cast_one]
    rw [Nat.add_mod_right] at hw
    simp [localBit,nh,hw,dvd_mul_right,Nat.mul_dvd_mul_right (dvd_mul_right L R) q] at diff
  intro h hh ne
  apply CharTwo.add_eq_zero.mpr
  by_cases h1 : L ∣ h ∧ h ∣ L*R
  · simp only [localBit,if_pos h1,if_pos (And.intro h1.1 (h1.2.trans (dvd_mul_right (L*R) q)))]
  rw [localBit,localBit,if_neg h1]
  split_ifs with act
  · have hq' : q ∣ h := by
      by_contra n
      exact h1 ⟨act.1,(prime.coprime_iff_not_dvd.mpr n).symm.dvd_of_dvd_mul_right act.2⟩
    have d := (cq.symm.of_dvd_left (dvd_mul_right L R)).mul_dvd_of_dvd_of_dvd act.1 hq'
    obtain ⟨k,ek⟩ := d
    have oh := Nat.coprime_two_left.mp
      ((Nat.coprime_two_left.mpr ho).of_dvd_right (Nat.mem_divisors.mp hh).1)
    have o := Nat.coprime_two_left.mp
      ((Nat.coprime_two_left.mpr oh).of_dvd_right (show k ∣ h by rw [ek]; exact dvd_mul_left _ _))
    have two : 3≤k := by
      have := Nat.odd_iff.mp o
      have n1 : k≠1 := by rintro rfl; simp at ek; contradiction
      omega
    have ht := Nat.mul_le_mul_left (L*q) two
    rw [← ek, Nat.mul_comm _ 3] at ht
    rw [Nat.mod_eq_of_lt (by omega)]
    unfold W
    rw [min_eq_left (by omega)]
    obtain ⟨t,ft⟩ := Nat.coprime_two_left.mp
      ((Nat.coprime_two_left.mpr ho).of_dvd_right (Nat.mem_divisors.mp hq).1)
    rw [ft,show 1+(2*t+1)=(t+1)+(t+1) by omega,Nat.cast_add,CharTwo.add_self_eq_zero]
  · rfl

end FirstPrimes.Spacing
