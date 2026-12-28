import FirstPrimes.SignAudit
import FirstPrimes.PrimeParity

namespace FirstPrimes.PrimeSignAudit
open FirstPrimes.SignAudit FirstPrimes.PrimeParity Finset

variable {p : ℕ} [Fact p.Prime]

theorem prime_sum (big : 5 < p) (v : ℕ) : interval p v = (J p v:ZMod 2) := by
  have hp := (Fact.out : p.Prime)
  have op := hp.eq_two_or_odd.resolve_left (by omega)
  have eq : (range p).filter (fun j => p.Coprime j ∧ p<6*j ∧ 2*j<p) =
      Icc (p/6+1) (p/2) := by
    ext j
    rw [mem_filter,mem_range,mem_Icc]
    constructor
    · intro h;omega
    · intro h
      refine ⟨by omega,hp.coprime_iff_not_dvd.mpr (fun d => ?_),by omega,by omega⟩
      have := Nat.le_of_dvd (by omega : 0 < j) d;omega
  rw [interval,J,eq,Int.cast_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_comm,← Nat.cast_mul,← Int.natCast_ediv,Int.cast_natCast]

theorem prime_zero (big : 5 < p) : interval p 1 = 0 := by
  have eq : J p 1 = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [mul_one,Nat.div_eq_of_lt (by have := mem_Icc.mp hj;omega)]
  simpa [eq] using prime_sum big 1

theorem prime (big : 5 < p) (e : ZMod 2) : ¬ SignLaw p 1 p e := by
  intro law
  have hp := (Fact.out : p.Prime)
  have aux (v : ℕ) (o : v%2=1) (c : p.Coprime v) :
      J p v % 2 = if legendreSym p v = -1 then e.val else 0 := by
    have r := law 1 v (by decide) (by rw [Int.natCast_dvd];exact hp.not_dvd_one)
      (by exact_mod_cast (Nat.odd_iff.mpr o)) (by simpa using c.symm)
    rw [one_mul,prime_zero big,add_zero,prime_sum big] at r
    simp only [Nat.cast_one,one_dvd,true_and,← legendreSym.eq_neg_one_iff] at r
    rw [← ZMod.val_natCast,r]
    split <;> simp
  obtain ⟨⟨u,o,c,j⟩,⟨v,a,b,ne⟩⟩ := witnesses p big
  have r := aux u o c
  have one : e.val=1 := by split at r <;> omega
  have h := aux v a b
  rw [one] at h
  have nz : (↑(v:ℤ):ZMod p) ≠ 0 := by
    rw [Int.cast_natCast,Ne,ZMod.natCast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp b
  apply ne
  rw [neg_one_pow_eq_pow_mod_two,h]
  split
  next e => rw [e,pow_one]
  next e =>
    rw [pow_zero,eq_comm,legendreSym.eq_one_iff p nz]
    exact not_not.mp (mt (legendreSym.eq_neg_one_iff p).mpr e)

end FirstPrimes.PrimeSignAudit
