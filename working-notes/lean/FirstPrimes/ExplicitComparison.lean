import FirstPrimes.JacobiReduction

/-! Fix the trace and conjugate choice in the comparison. We verify the
trace relation directly from the divisibility of U or V. -/
namespace FirstPrimes.ExplicitComparison
open FirstPrimes.Lucas FirstPrimes.LucasTarget FirstPrimes.RankFactors
open FirstPrimes.TraceUnits FirstPrimes.SignAudit

def B (P C : ℤ) (a : ℕ) := V P C (2^(a-1)*2)
def coeff (C : ℤ) (a : ℕ) := if a=0 then C else (-C)^(2^(a-1))

def Reciprocity : Prop :=
  ∀ P C : ℤ, Admissible P C → ∀ a m : ℕ, 3<m → Odd m →
    ∀ t : ℤ, B P C a + coeff C a * t ≡ 0 [ZMOD A P C (2^a*m)] →
    ∀ x u : ℤ, Odd x → ¬(m:ℤ) ∣ x → Odd u → u.natAbs.Coprime m →
      jacobiSym (eval t m (decide (coeff C a % 4 = 3)) x u) (part P C (2^a*m)) =
        sign (interval m (x*u) + interval m x)

variable {P C t M v b : ℤ} {m n : ℕ}

theorem cop (h : Admissible P C) (hn : 1<n) : IsCoprime (A P C n) C := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  change (A P C n).natAbs.Coprime C.natAbs
  apply Nat.coprime_of_dvd
  intro p hp dp dc
  haveI : Fact p.Prime := ⟨hp⟩
  exact (CycloOrder.order_test (p:=p) (factors h) hn
    (CycloOrder.positive h.pos h.disc (by omega : 0<n)).ne' h.cop (Int.natCast_dvd.mpr dp)).1
    (Int.natCast_dvd.mpr dc)

theorem scale (e : b+v*t ≡ 0 [ZMOD M]) (n : ℕ) :
    V b (-(v^2)) n ≡ (-v)^n * V t (-1) n [ZMOD M] := by
  have r : b ≡ -v*t [ZMOD M] := by simpa using e.add_right (-(v*t))
  induction n using Nat.twoStepInduction with
  | zero => simp [V]
  | one => simpa [V] using r
  | more n ih jh =>
    rw [V.eq_3,V.eq_3]
    apply ((r.mul jh).add (Int.ModEq.mul_left (-(v^2)) ih)).trans
    simp only [Nat.succ_eq_add_one,pow_succ]
    rw [Int.modEq_iff_dvd]
    convert dvd_zero M using 1
    ring

theorem doubling (P C : ℤ) (n : ℕ) :
    V P C (n*2) = V P C n ^ 2 - 2*(-C)^n := by
  rw [V_mul,V.eq_3,V.eq_2,V.eq_1]
  ring

theorem odd_relation (h : Admissible P C) (hm : 3<m) :
    V (B P C 0) (-((coeff C 0)^2)) m ≡ (-coeff C 0)^m*2 [ZMOD A P C (2^0*m)] := by
  simp only [B,coeff,if_true,Nat.zero_sub,pow_zero,one_mul]
  rw [show C^2=(-C)^2 by ring,← V_mul,mul_comm 2,doubling,Int.modEq_iff_dvd]
  have du : A P C m ∣ U P C m :=
    ⟨_,CycloOrder.factor_split (factors h) (by omega : 1<m)⟩
  rw [show (-C)^m*2-(V P C m^2-2*(-C)^m) = -((P^2+4*C)*U P C m^2) by
    rw [← sampled_discriminant];ring]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_pow du (by decide : (2:ℕ) ≠ 0)) _)

theorem even_relation (h : Admissible P C) (hm : 3<m) (o : Odd m) (a : ℕ) :
    V (B P C (a+1)) (-((coeff C (a+1))^2)) m ≡
      (-coeff C (a+1))^m*2 [ZMOD A P C (2^(a+1)*m)] := by
  let j := 2^a*m
  have hj := Nat.le_mul_of_pos_left m (by positivity : 0<2^a)
  have ne : 2^(a+1)*m=j*2 := by unfold j;rw [pow_succ];ring
  have dv : A P C (j*2) ∣ V P C j := by
    have l : 1<j*2 := by unfold j;omega
    have t := CycloOrder.cofactor (factors h) l
      (CycloOrder.positive h.pos h.disc (by omega : 0<j*2)).ne' (j:=j) (k:=2) rfl (by omega)
    simpa [U] using t
  simp only [B,coeff,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,ne]
  rw [← pow_mul,← V_mul,mul_right_comm (2^a) 2 m,doubling,o.neg_pow,← pow_mul,
    Int.modEq_iff_dvd]
  rw [show -((-C)^(2^a*m))*2-(V P C (2^a*m)^2-2*(-C)^(2^a*m)) = -V P C j^2 by
    unfold j;ring]
  exact dvd_neg.mpr (dvd_pow dv (by decide : (2:ℕ) ≠ 0))

theorem comparison (r : Reciprocity) : JacobiReduction.Comparison := by
  intro P C h a m hm o
  have l := Nat.le_mul_of_pos_left m (by positivity : 0<2^a)
  have c : IsCoprime (A P C (2^a*m)) (coeff C a) := by
    have c := cop h (by omega : 1<2^a*m)
    unfold coeff
    split
    · exact c
    · exact c.neg_right.pow_right
  obtain ⟨w,z,hz⟩ := c
  let t := -B P C a*z
  have e : B P C a + coeff C a*t ≡ 0 [ZMOD A P C (2^a*m)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-B P C a*w,?_⟩
    unfold t
    linear_combination (B P C a)*hz
  refine ⟨t,decide (coeff C a % 4 = 3),?_,r P C h a m hm o t e⟩
  have rel : V (B P C a) (-(coeff C a^2)) m ≡
      (-coeff C a)^m*2 [ZMOD A P C (2^a*m)] := by
    cases a with
    | zero => exact odd_relation h hm
    | succ k => exact even_relation h hm o k
  have z1 := (scale e m).symm.trans rel
  rw [Int.modEq_iff_dvd,← mul_sub] at z1
  rw [Int.modEq_iff_dvd]
  have cd : IsCoprime (A P C (2^a*m)) (coeff C a) := ⟨w,z,hz⟩
  exact cd.neg_right.pow_right.dvd_of_dvd_mul_left z1

theorem target (r : Reciprocity) : Target := JacobiReduction.target (comparison r)

end FirstPrimes.ExplicitComparison
