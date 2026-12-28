import FirstPrimes.FiberCorrelation

namespace FirstPrimes.PrimeInversion
open Finset

theorem lift_power (p : ℕ) (a b : ℤ) (h : (a:ZMod p)=b) (e : ℕ) :
    (a:ZMod (p^(e+1)))^(p^e)=(b:ZMod (p^(e+1)))^(p^e) := by
  have start : (p:ℤ) ∣ a-b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,h,sub_self]
  have d (k : ℕ) : (p:ℤ)^(k+1) ∣ a^(p^k)-b^(p^k) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      have ge : (p:ℤ) ∣ ∑ i ∈ range p, (a^(p^k))^i * (b^(p^k))^(p-1-i) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sum]
        simp only [Int.cast_mul,Int.cast_pow,h,geom_sum₂_self,ZMod.natCast_self,zero_mul]
      rw [pow_succ' (p:ℤ) (k+1),pow_succ p k,pow_mul,pow_mul,← geom_sum₂_mul]
      exact mul_dvd_mul ge ih
  have v : (↑(p^(e+1):ℕ):ℤ) ∣ a^(p^e)-b^(p^e) := by rw [Nat.cast_pow];exact d e
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,Int.cast_pow,sub_eq_zero] at v
  exact v

theorem auxiliary (L : ℕ) (o : Odd L) :
    ∃ p b : ℕ, p.Prime ∧ Odd p ∧ p.Coprime L ∧ 0<b ∧ (2:ZMod p)^b = -1 := by
  let b := L.totient
  have pb : 0 < b := Nat.totient_pos.mpr (by obtain ⟨s,hs⟩ := o;omega)
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (show 2^b+1≠1 by have : 0 < 2^b := (by positivity);omega)
  have op : Odd p := hp.odd_of_ne_two (by
    intro h
    rw [h] at d
    have : 2 ∣ 2^b := dvd_pow_self _ pb.ne'
    omega)
  have e : (2:ZMod p)^b = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr d
  refine ⟨p,b,hp,op,hp.coprime_iff_not_dvd.mpr ?_,pb,e⟩
  intro dp
  have u : IsUnit (2:ZMod L) := by
    rw [← Nat.cast_ofNat,ZMod.isUnit_iff_coprime];exact Nat.coprime_two_left.mpr o
  have h : (2:ZMod L)^b = 1 := by
    exact (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val (ZMod.pow_totient u.unit))
  have q := congrArg (ZMod.castHom dp (ZMod p)) h
  rw [map_pow,map_ofNat,map_one,e] at q
  have z : (2:ZMod p)=0 := by rw [show (2:ZMod p)=1+1 by ring];exact neg_eq_iff_add_eq_zero.mp q
  have nd : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using z)
  exact (by obtain ⟨s,hs⟩ := op;have := hp.two_le;have := Nat.le_of_dvd (by decide : 0<2) nd;omega)

theorem invert {p b : ℕ} (hp : p.Prime) (op : Odd p) (h : (2:ZMod p)^b = -1)
    (e : ℕ) (x : (ZMod (p^(e+1)))ˣ) :
    (x^(p-1))^(2^(b*p^e)) = (x^(p-1))⁻¹ := by
  have a := lift_power p ((2:ℤ)^b) (-1) (by simpa using h) e
  push_cast at a
  rw [← pow_mul,op.pow.neg_one_pow] at a
  have r : p^(e+1) ∣ 2^(b*p^e)+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by simp [a])
  have dv := dvd_trans (pow_dvd_pow p (Nat.le_succ e)) r
  obtain ⟨t,ht⟩ := dv
  have t1 := ZMod.pow_totient x
  rw [Nat.totient_prime_pow hp (by omega),Nat.add_sub_cancel,mul_comm,pow_mul] at t1
  rw [← mul_eq_one_iff_eq_inv,← pow_succ,ht,pow_mul,t1,one_pow]

end FirstPrimes.PrimeInversion
