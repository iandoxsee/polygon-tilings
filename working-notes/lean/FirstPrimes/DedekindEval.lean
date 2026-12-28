import FirstPrimes.SignPeriod

/-! A small evaluator for ordinary Dedekind sums, proved correct from
the same finite reciprocity theorem. The recursion uses natural remainders. -/
namespace FirstPrimes.DedekindEval
open FirstPrimes.PeriodBridge FirstPrimes.GridBoundary FirstPrimes.DirectMove
open FirstPrimes.EndpointLaw FirstPrimes.TripleLift FirstPrimes.PathEight
open FirstPrimes.WeightPath FirstPrimes.TransferBits

theorem modulo (n a : ℕ) (hn : 0 < n) : ded a n = ded (a%n : ℕ) n := by
  letI : NeZero n := ⟨hn.ne'⟩
  rw [ded,ded,zm,zm,Int.cast_natCast,Int.cast_natCast,
    show (↑(a%n : ℕ):ZMod n) = a by rw [← ZMod.val_natCast,ZMod.natCast_zmod_val]]

theorem invert (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (co : n.Coprime m) :
    ded m n = ((n:ℚ)^2+(m:ℚ)^2+1)/(12*(n*m))-1/4-ded n m := by
  have h := GridLaw.three n m 1 hn hm (by decide) co
  have e : S m 1 n = S m n 1 := by
    unfold S
    apply Finset.sum_congr rfl
    exact fun _ _ => mul_comm _ _
  have z : S 1 n m = 0 := by simp [S,SawMove.A]
  rw [unpack _ hn,unpack _ hm]
  simp only [Nat.cast_one,e,z,Nat.gcd_one_right,Nat.gcd_one_left,one_pow,mul_one,add_zero] at h
  have p : (0:ℚ) < n := by exact_mod_cast hn
  have q : (0:ℚ) < m := by exact_mod_cast hm
  rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq,eq_div_iff (by positivity),mul_comm]
  exact h

def eval : ℕ → ℕ → ℕ → ℚ
  | 0, _, _ => 0
  | f+1, n, a =>
    let m := a%n
    if m = 0 then 0 else
      ((n:ℚ)^2+(m:ℚ)^2+1)/(12*(n*m))-1/4-eval f m n

theorem exact_eval (f n a : ℕ) (hn : 0 < n) (co : n.Coprime a) (sf : n ≤ f) :
    ded a n = eval f n a := by
  induction f generalizing n a with
  | zero => omega
  | succ f ih =>
    rw [modulo _ _ hn,eval]
    split
    next z => simp [z,ded,D,SawMove.A]
    next nz =>
      have cm : n.Coprime (a%n) := by
        rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec n a] at co
        exact Nat.Coprime.symm co
      have p := Nat.pos_of_ne_zero nz
      rw [invert n (a%n) hn p cm,ih _ _ p cm.symm (by have := Nat.mod_lt a hn;omega)]

def localValue (a c v : ℕ) :=
  v*eval (c/v) (c/v) a - (v:ℚ)^2*eval c c a

def rho (k : ℕ) (ps : List ℕ) (a c : ℕ) : ℚ :=
  -12 * mob k ps (localValue a c)

def test (k : ℕ) (ps : List ℕ) (a c : ℕ) : ℚ :=
  rho k ps a c - rho k ps a (2*c)

theorem rho_eq {k : ℕ} {ps : List ℕ} (l : Level k ps) (a c : ℕ) (hc : 0 < c)
    (co : c.Coprime a) (dv : k ∣ c) :
    R k ps (a,c) = rho k ps a c := by
  unfold R rho
  congr 1
  apply agree l
  intro v hv d
  have e : v*(c/v) = c := Nat.mul_div_cancel' (dvd_trans d dv)
  have h : 0 < c/v := Nat.pos_of_mul_pos_left (show 0 < v*(c/v) by rw [e];exact hc)
  have r : c/v ∣ c := by exact ⟨v,(mul_comm _ _).trans e |>.symm⟩
  simp only [endpoint,Int.toNat_natCast,localValue,exact_eval c c a hc co (le_refl _),
    exact_eval (c/v) (c/v) a h (co.coprime_dvd_left r) (le_refl _)]

theorem test_eq {k : ℕ} {ps : List ℕ} (l : Level k ps) (a c : ℕ) (hc : 0 < c)
    (co : c.Coprime a) (odd : Odd a) (dv : k ∣ c) :
    period k ps (a,c) = test k ps a c := by
  have h : ColumnPath.half (a,c) = ((a:ℤ),(↑(2*c:ℕ):ℤ)) := by
    have t : ColumnPath.flip (a,c) = true := by
      obtain ⟨s,hs⟩ := odd
      simp [ColumnPath.flip];omega
    simp [ColumnPath.half,t]
  have two := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ a by obtain ⟨s,hs⟩ := odd;omega)
  rw [period,h,test,rho_eq l a c hc co dv,rho_eq l _ _ (by positivity)
    (Nat.coprime_mul_iff_left.mpr ⟨two,co⟩) (dvd_mul_of_dvd_right dv _)]

end FirstPrimes.DedekindEval
