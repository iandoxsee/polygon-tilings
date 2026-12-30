import StrictLift
import Mathlib.Data.Finset.Range
namespace FirstPrimes.RoughLift
open scoped Classical

/-- Clear also excludes signed representatives, including negative z. -/
theorem clearSigned {d M Y a b r y : ℕ} {z : ℤ} (ok : Clear d M Y a b)
    (dp : 0<d) (cop : d.Coprime r) (rd : r<d) (yo : y%2=1) (yu : y≤Y)
    (opp : a%2≠b%2)
    (rep : 2*(b:ℤ) ∣ z*M+(a:ℤ)*y-b) :
    |z| * d ≠ (b:ℤ)*r := by
  intro e
  obtain ⟨j,hj⟩ := rep
  have parity : z%2=1 := by
    have h : (z*M+(a:ℤ)*y)%2=(b:ℤ)%2 := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      rw [hj,mul_assoc];omega
    rw [Int.add_emod, Int.mul_emod, Int.mul_emod (a:ℤ), show (y:ℤ)%2=1 by omega] at h
    by_contra bad
    rw [show z%2=0 by omega] at h
    simp at h
    omega
  have bdiv : (b:ℤ) ∣ z*M+(a:ℤ)*y := ⟨1+2*j,by linarith only [hj]⟩
  by_cases pos : 0≤z
  · apply ok y (by omega) yu z.toNat r
    refine ⟨?_,by omega,cop,?_⟩
    · rw [← Int.natCast_dvd_natCast, Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg pos,
        Nat.cast_mul]; exact bdiv
    · rw [abs_of_nonneg pos] at e
      have ee : (d:ℤ)*z.toNat=b*(r:ℤ) := by rw [Int.toNat_of_nonneg pos,mul_comm,e]
      exact_mod_cast ee
  · rw [abs_of_neg (by omega)] at e
    have pb : (0:ℤ) ≤ b := by positivity
    have pd : (0:ℤ) < d := by positivity
    have hb := mul_le_mul_of_nonneg_left (show (r:ℤ) ≤ d by omega) pb
    have low : -z ≤ (b:ℤ) := le_of_mul_le_mul_right (e.le.trans hb) pd
    let k := (z+2*(b:ℤ)).toNat
    have ke : (k:ℤ) = z+2*(b:ℤ) := Int.toNat_of_nonneg (by omega)
    apply ok y (by omega) yu k (2*d-r)
    refine ⟨?_,by omega,?_,?_⟩
    · rw [← Int.natCast_dvd_natCast,Nat.cast_add,Nat.cast_mul,ke,Nat.cast_mul]
      exact ⟨1+2*j+2*M,by linarith only [hj]⟩
    · let l := d.gcd (2*d-r)
      have h : l ∣ 2*d-r+r := by
        rw [Nat.sub_add_cancel (by omega)]
        exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
      have hh := (Nat.dvd_add_iff_right (Nat.gcd_dvd_right _ _)).mpr h
      exact Nat.eq_one_of_dvd_one (show l ∣ 1 by
        rw [← cop.gcd_eq_one];exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hh)
    · have ee : (d:ℤ)*k=b*(↑(2*d-r) : ℤ) := by
        rw [ke,Int.natCast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
        linarith only [e]
      exact_mod_cast ee

def ExactHit (M Z a b y : ℕ) : Prop :=
  ∃ z : ℤ, (2*(b:ℤ)) ∣ z*M + (a:ℤ)*y - b ∧ |z*M+(a:ℤ)*y| ≤ (b:ℤ)*Z

noncomputable def exactCount (M Z Y a b : ℕ) : ℕ :=
  ((Finset.range (Y+1)).filter (fun y => y%2=1 ∧ y.Coprime M ∧ ExactHit M Z a b y)).card % 2

def Precise (M Z d r Y a b : ℕ) : Prop :=
  b * |(d:ℤ)*Z-r*(M:ℤ)| + (d:ℤ)*a*Y < (M:ℤ)

/-- A one-unit gap in the integral comparison survives the perturbation. -/
theorem perturbBit {M Z d r Y a b y : ℕ} {z : ℤ}
    (dp : 0<d) (yu : y≤Y) (prec : Precise M Z d r Y a b)
    (nt : |z| * d ≠ (b:ℤ)*r) :
    |z| * d < (b:ℤ)*r ↔ |z*M+(a:ℤ)*y| ≤ (b:ℤ)*Z := by
  unfold Precise at prec
  have bd := abs_le.mp (abs_abs_sub_abs_le (z*M+(a:ℤ)*y) (z*M))
  rw [add_sub_cancel_left,abs_mul z,abs_of_nonneg (show (0:ℤ)≤M by positivity),
      abs_of_nonneg (show (0:ℤ)≤(a:ℤ)*y by positivity)] at bd
  have bd1 := mul_le_mul_of_nonneg_left bd.1 (show (0:ℤ) ≤ d by positivity)
  have bd2 := mul_le_mul_of_nonneg_left bd.2 (show (0:ℤ) ≤ d by positivity)
  have bd3 := mul_le_mul_of_nonneg_left (show (y:ℤ) ≤ Y by omega)
    (show (0:ℤ) ≤ (d:ℤ)*a by positivity)
  have de := abs_le.mp (le_refl |(d:ℤ)*Z-r*(M:ℤ)|)
  have de1 := mul_le_mul_of_nonneg_left de.1 (show (0:ℤ) ≤ b by positivity)
  have de2 := mul_le_mul_of_nonneg_left de.2 (show (0:ℤ) ≤ b by positivity)
  have mp : (0:ℤ) ≤ M := by positivity
  constructor
  · intro h
    have gap := mul_le_mul_of_nonneg_right (show |z| * d + 1 ≤ (b:ℤ)*r by omega) mp
    apply le_of_mul_le_mul_left _ (show (0:ℤ)<d by positivity)
    linarith only [bd2,bd3,prec,de1,gap]
  · intro h
    by_contra bad
    have gap := mul_le_mul_of_nonneg_right (show (b:ℤ)*r + 1 ≤ |z| * d by omega) mp
    have upper := mul_le_mul_of_nonneg_left h (show (0:ℤ)≤d by positivity)
    linarith only [bd1,bd3,prec,de2,gap,upper]

theorem replaceCutoff {M Z d r Y a b : ℕ} (dp : 0<d) (cop : d.Coprime r)
    (rd : r<d) (opp : a%2≠b%2) (prec : Precise M Z d r Y a b)
    (ok : Clear d M Y a b) :
    strictCount M d r Y a b = exactCount M Z Y a b := by
  unfold strictCount exactCount
  congr 2
  apply Finset.filter_congr
  intro y hy
  have yu : y≤Y := Nat.le_of_lt_succ (Finset.mem_range.mp hy)
  apply and_congr_right
  intro yo
  apply and_congr_right
  intro _
  unfold Hit ExactHit
  apply exists_congr
  intro z
  apply and_congr_right
  intro rep
  exact perturbBit dp yu prec (clearSigned ok dp cop rd yo yu opp rep)

/-- What is used from the exact mixed comparison for the finite proof. -/
structure RangeInput (M Z Y d r bound : ℕ) : Prop where
  compare : ∀ a b, 0<a → 0<b → a≤bound → b≤bound → a%2≠b%2 →
    exactCount M Z Y a b = exactCount M Z Y b a
  precise : Precise M Z d r Y bound bound

theorem RangeInput.swap {M Z Y d r B a b : ℕ} (law : RangeInput M Z Y d r B)
    (dp : 0<d) (cop : d.Coprime r) (rd : r<d)
    (ap : 0<a) (bp : 0<b) (au : a≤B) (bu : b≤B) (opp : a%2≠b%2)
    (ac : Clear d M Y a b) (bc : Clear d M Y b a) :
    strictCount M d r Y a b = strictCount M d r Y b a := by
  have narrow (i j : ℕ) (il : i≤B) (jl : j≤B) : Precise M Z d r Y i j := by
    apply lt_of_le_of_lt _ law.precise
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast jl) (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast il) (by positivity)) (by positivity)
  rw [replaceCutoff dp cop rd opp (narrow _ _ au bu) ac,
      replaceCutoff dp cop rd opp.symm (narrow _ _ bu au) bc]
  exact law.compare a b ap bp au bu opp

theorem Walk.upper {L u t x v s a b E : ℕ} (path : Walk L u t x v s a b)
    (lp : 1≤L) (hp : 0<u) (lt : u<L) (init : x=u*t+E ∨ x+E=u*t) :
    v ≤ L ∧ a ≤ v*t+L*E ∧ b ≤ s*t+L*E := by
  induction path with
  | start =>
    have h : E ≤ L*E := by simpa using Nat.mul_le_mul_right E lp
    exact ⟨le_rfl,by omega,by omega⟩
  | @step v s z a b c k path _ _ hz e ih =>
    obtain ⟨_,_,_,sv,det,_⟩ := path.data lp hp lt init (show t ≡ 1 [MOD 1] by simp [Nat.ModEq,Nat.mod_one]) (one_dvd _)
    have ds := detStep det e
    refine ⟨sv.le.trans ih.1,ih.2.2,?_⟩
    have h := Nat.mul_le_mul_left z ih.2.2
    have h' := Nat.mul_le_mul_right (L*E) hz
    apply Nat.le_of_mul_le_mul_left _ (show 0<s by omega)
    rcases ds with eq|eq <;> linarith only [eq,h,h',Nat.zero_le (L*E)]
#print axioms clearSigned
#print axioms perturbBit
#print axioms replaceCutoff
#print axioms RangeInput.swap
end FirstPrimes.RoughLift
