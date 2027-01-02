import Audit27
import Mathlib.Analysis.Complex.ExponentialBounds

/- Coefficient descent at fixed index and the numerical and algebraic lemmas
   for the two rotated degree-eight marks. -/
namespace Granville.Parity40
open LayerPrimitive
variable {P Q : ℤ} {n t : ℕ}

/-- Taking t-th powers of both roots preserves an odd witness at the
    SAME index when gcd(t,n)=1 and t<n-1. -/
theorem sameIndex (hp : Admissible P Q) (ht : 0<t) (hs : t+1<n)
    (cop : Nat.Coprime n t) (hw : HasWitness P Q n) :
    HasWitness (V P Q t) (Q^t) n := by
  obtain ⟨p,i,pr,disc,first,h1,h2⟩ := hw
  have hit : (p:ℤ) ∣ U P Q n :=
    dvd_trans (dvd_pow_self _ (by omega : 2*i+1 ≠ 0)) h1
  have pos : 0 < n := by omega
  have bd := LucasRank.rank_bound pr disc pos hit first
  have pt : ¬ p ∣ t := fun h => by have := Nat.le_of_dvd ht h; omega
  have clean := first t ht (by omega)
  have law := rankLaw pr disc pos hit first
  obtain ⟨_,mul,ds⟩ := powerPair hp ht
  obtain ⟨l,eq,hl⟩ := LucasLift.lift pr
    (LucasDiscriminant.consecutive pr (admissibleCp hp)) hit pt
  have exactPow (j : ℕ) : (p:ℤ)^j ∣ U P Q n ↔ (p:ℤ)^j ∣ U (V P Q t) (Q^t) n := by
    rw [← intpow,← intpow,← pr.cancel hl, mul_comm l,← eq,Nat.mul_comm n t,
      mul,Int.natAbs_mul,pr.cancel (mt cast_dvd.mp clean)]
  refine ⟨p,i,pr,?_,?_,(exactPow _).mp h1,mt (exactPow _).mpr h2⟩
  · rw [ds,sq (U P Q t)]
    exact fun h => (pr.zsplit ((pr.zsplit h).resolve_left disc)).elim clean clean
  · intro j hj jn h
    have d : n ∣ t*j := (law _).mp (by rw [mul];exact dvd_mul_of_dvd_right h _)
    exact Nat.not_dvd_of_pos_of_lt hj jn (cop.dvd_of_dvd_mul_left d)

/-- Cubing a ratio of trace x-2 gives shifted trace x(x-3)^2. -/
theorem cubeTrace {K : Type*} [Field K] {b : K} (hb : b ≠ 0) :
    b^3 + (b^3)⁻¹ + 2 = (b + b⁻¹ + 2)*(b + b⁻¹ + 2 - 3)^2 := by
  field_simp
  ring

theorem fifthTrace {K : Type*} [Field K] {b : K} (hb : b ≠ 0) :
    b^5 + (b^5)⁻¹ + 2 = (b + b⁻¹ + 2)*((b + b⁻¹ + 2)^2 - 5*(b + b⁻¹ + 2) + 5)^2 := by
  field_simp
  ring

/-- Formula for the dihedral cover and its square-root inverse. -/
theorem dihedral {K : Type*} [Field K] [CharZero K] {r z X : K}
    (hr : r^2 = 1-X) (hz : z^4*(r+1) = r-1) :
    X*(1-z^4)^2 = -4*z^4 := by
  linear_combination (1-z^4)^2 * hr + (r*(1-z^4)+1+z^4)*hz

/-- The two rotated rational charts differ by the transformation
    sending the coordinate flags to the diagonal flags. -/
theorem quarterTurn {K : Type*} [Field K] {i z : K} (hi : i^2 = -1) :
    (i*z+1) * (i*(z-1) - (z+1)) =
    (i*(i*z-1)) * (i*(z-1) + (z+1)) := by
  linear_combination (-i*z^2 + i*z - z - 1) * hi

/-- Crossing the midpoint of a quadratic lift is harmless at even valuations:
    exact divisibility allows a square root in an unramified extension when
    the residual unit has a square root there. This is the field identity. -/
theorem squarePullback {K : Type*} [Field K] {X π u b : K} {j : ℕ}
    (hv : 1-X = π^(2*j)*u) (hu : b^2=u) :
    (π^j*b)^2 = 1-X := by
  rw [hv,mul_pow,hu,← pow_mul,Nat.mul_comm]

/-- The two flag gains at T=9/4, contact ratio 187/200, averaged. -/
theorem flagGain :
    (Real.sqrt (9/4 * (0.935:ℝ) * 1.065) *
      (1 + Real.sqrt (1/Real.sqrt 2)) - 2) / 1.25 > 0.604 := by
  have s := Real.sqrt_nonneg 2
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have r : Real.sqrt 2 < 1.41422 := by nlinarith
  have l : 0.7071 < 1/Real.sqrt 2 := by
    apply (lt_div_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr
    linarith
  have z : 0.84089 ≤ Real.sqrt (1/Real.sqrt 2) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1/Real.sqrt 2 by positivity),
               Real.sqrt_nonneg (1/Real.sqrt 2)]
  have w : 1.4968 ≤ Real.sqrt (9/4 * (0.935:ℝ) * 1.065) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 9/4 * (0.935:ℝ) * 1.065 by norm_num),
               Real.sqrt_nonneg (9/4 * (0.935:ℝ) * 1.065)]
  have v := mul_le_mul w (show (1:ℝ) + 0.84089 ≤ 1 + Real.sqrt (1/Real.sqrt 2) by linarith) (by norm_num) (by positivity)
  apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 1.25)).mpr
  exact (by norm_num : (0.604:ℝ)*1.25 < 1.4968*(1+0.84089)-2).trans_le (sub_le_sub_right v 2)

/-- Odd mass can include inherited primes. The two bounds are precisely the
    unformalized local-and-global comparison in parity40.md. -/
theorem oddMass {H h m J G : ℝ} (lower : 0.604*(H/2) - 6*Real.log 2 -
     (1.5*h + 1.5*Real.log 2) - m - J/2 ≤ G)
    (upper : G ≤ H/4 + 1.14 - 0.84) :
    0.052*H < 1.5*h + m + J/2 + 5.6 := by
  linarith [Real.log_two_lt_d9]

/-- For nontrivial twists, the discriminant primes cost at most half. -/
theorem twistedMass {H h m J G : ℝ} (lower : 0.604*(H/2) - 6*Real.log 2 -
     (h + Real.log 2) - m - J/2 ≤ G)
    (upper : G ≤ H/4 + 1.14 - 0.84) :
    0.052*H < h + m + J/2 + 5.2 := by
  linarith [Real.log_two_lt_d9]

theorem complexBound {h p : ℝ} (hh : 1/3 ≤ h) (hp : 31 ≤ p)
    (cost : 0.052*(p*h) < 1.5*h + 5.6) :
    p < 352 ∧ (0.052*p - 1.5)*h < 5.6 ∧ h < 50 := by
  refine ⟨?_,by linarith,?_⟩
  · nlinarith [mul_nonneg (show 0 ≤ 0.052*p - 1.5 by linarith)
                          (show 0 ≤ h-1/3 by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ p-31 by linarith) (show 0 ≤ h by linarith)]

theorem realBound {h p : ℝ} (hh : 1/3 ≤ h) (hp : 31 ≤ p)
    (cost : (p-1)*h - Real.log 2 - Real.log p ≤ 0.8*(p*h)+4.8*h+40) :
    p < 800 ∧ (0.2*p-5.8)*h ≤ 41 + Real.log p := by
  have r := Real.log_two_lt_d9
  refine ⟨?_,by linarith⟩
  have bound := Real.log_le_sub_one_of_pos (show 0 < p / 256 by linarith)
  rw [Real.log_div (by linarith) (by norm_num),
      show (256:ℝ) = 2^8 by norm_num,Real.log_pow] at bound
  norm_num at bound
  nlinarith [mul_nonneg (show 0 ≤ 0.2*p-5.8 by linarith) (show 0 ≤ h-1/3 by linarith)]

#print axioms sameIndex
#print axioms cubeTrace
#print axioms fifthTrace
#print axioms twistedMass
#print axioms dihedral
#print axioms quarterTurn
#print axioms squarePullback
#print axioms flagGain
#print axioms oddMass
#print axioms complexBound
#print axioms realBound
end Granville.Parity40
