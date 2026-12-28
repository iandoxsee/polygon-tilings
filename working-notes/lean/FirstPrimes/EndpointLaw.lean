import FirstPrimes.EdgeLaw

namespace FirstPrimes.EndpointLaw
open FirstPrimes.GridBoundary FirstPrimes.DirectMove FirstPrimes.TripleLift
open FirstPrimes.PeriodBridge FirstPrimes.ColumnPath Finset
open FirstPrimes.SawMove (A distribution periodic)

theorem blocks (v m : ℕ) (f : ℕ → ℚ) :
    ∑ i ∈ range (v*m), f i = ∑ i ∈ range m, ∑ j ∈ range v, f (j*m+i) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    simp_rw [sum_range_succ (n:=v)]
    rw [sum_add_distrib]

theorem unpack (n : ℕ) (hn : 0 < n) (a : ℤ) : ded a n = S n a 1 := by
  have h : (0:ℚ)< n := by exact_mod_cast hn
  rw [ded,d_eq,mul_div_cancel_left₀ _ h.ne']

theorem reduce (a : ℤ) (v m : ℕ) (hv : 0 < v) (hm : 0 < m) :
    ded (a*v) (v*m) = ded a m := by
  letI : NeZero v := ⟨hv.ne'⟩
  have p : (0:ℚ) < v := by exact_mod_cast hv
  have q : (0:ℚ) < m := by exact_mod_cast hm
  rw [unpack _ (by positivity),unpack _ hm,S,S,blocks]
  apply sum_congr rfl
  intro i _
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_one,one_mul,Nat.cast_add,Nat.cast_mul]
  have first (j : ℕ) :
      A (a*v*((j*m+(i:ℚ))/(v*m))) = A (a*(i/(m:ℚ))) := by
    rw [show a*v*((j*m+(i:ℚ))/(v*m)) = a*(i/(m:ℚ)) + (↑(a*j:ℤ):ℚ) by
      push_cast; field_simp; ring,periodic]
  have second (j : ℕ) : ((j*m+(i:ℚ))/(v*m)) = i/(v*(m:ℚ)) + (j:ℚ)/v := by
    field_simp
    ring
  simp_rw [first,second]
  rw [← mul_sum,← sum_val v (fun j => A (i/(v*(m:ℚ))+(j:ℚ)/v)),distribution,
    show (v:ℚ)*(i/(v*(m:ℚ))) = i/m by field_simp]

def value (v : ℕ) (a : Col) :=
  12*v*(ded (a.1*v) a.2.toNat - v*ded a.1 a.2.toNat)
def errorTerm (v : ℕ) (a : Col) :=
  (v.gcd a.2.natAbs:ℚ)^2 - (v:ℚ)^2

theorem finish (a : Col) (v : ℕ) (hv : 0 < v) (ha : 0 < a.2) (dv : (v:ℤ) ∣ a.2) :
    value v a = 12*endpoint a v ∧ errorTerm v a = 0 := by
  have t : v ∣ a.2.toNat := Int.natCast_dvd_natCast.mp (by rw [Int.toNat_of_nonneg ha.le];exact dv)
  have h : 0 < v*(a.2.toNat/v) := by rw [Nat.mul_div_cancel' t];omega
  have e := reduce a.1 v _ hv (Nat.pos_of_mul_pos_left h)
  rw [Nat.mul_div_cancel' t] at e
  constructor
  · rw [value,endpoint,e];ring
  · rw [errorTerm,Nat.gcd_eq_left (Int.natCast_dvd.mp dv),sub_self]

theorem step (a b : Col) (v : ℕ) (hv : 0 < v) (ha : 0 < a.2) (hb : 0 < b.2) (e : det a b = 1) :
    12*D v a.2 b.2 = value v b - value v a + 3*v*((v:ℚ)-1) +
      (b.2:ℚ)/a.2*errorTerm v a + (a.2:ℚ)/b.2*errorTerm v b := by
  have h := EdgeLaw.edge a.1 b.1 a.2.toNat b.2.toNat v (by omega) (by omega) hv
    (by rw [Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb.le];exact e)
  rw [Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb.le] at h
  unfold value errorTerm
  rw [show a.2.natAbs = a.2.toNat by omega,show b.2.natAbs = b.2.toNat by omega,
    ← Int.toNat_of_nonneg ha.le,← Int.toNat_of_nonneg hb.le] -- normalize casts
  simp only [Int.toNat_natCast,Int.cast_natCast]
  rw [Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb.le]
  exact h

end FirstPrimes.EndpointLaw
