import FirstPrimes.TracePlaces
import FirstPrimes.GlobalQR

noncomputable section
namespace FirstPrimes.SineUnit
open FirstPrimes.Lucas FirstPrimes.TracePlaces FirstPrimes.TraceQuotient
open FirstPrimes.LatticeBridge FirstPrimes.DropThree FirstPrimes.PhaseLaw
open Finset
open scoped Real
variable {m j : ℕ} {x u : ℤ}

theorem cosine (a : ℝ) (n : ℕ) :
    V (2 * Real.cos a) (-1) n = 2 * Real.cos (n*a) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [V]
  | one => simp [V]
  | more n h g =>
    rw [V.eq_3,g,h]
    have e := Real.cos_sub (((n:ℝ)+1)*a) a
    rw [show ((n:ℝ)+1)*a-a=n*a by ring] at e
    push_cast
    rw [e,show ((n:ℝ)+2)*a=((n:ℝ)+1)*a+a by ring,Real.cos_add]
    ring

theorem sum_sin (a : ℝ) (n : ℕ) :
    (1 + ∑ j ∈ range n, 2 * Real.cos (2*(j+1:ℝ)*a)) * Real.sin a =
      Real.sin ((2*n+1:ℝ)*a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,← add_assoc,add_mul,ih]
    have e := Real.sin_sub (2*((n:ℝ)+1)*a) a
    rw [show 2*((n:ℝ)+1)*a-a=(2*n+1:ℝ)*a by ring] at e
    push_cast
    rw [e,show (2*((n:ℝ)+1)+1)*a=2*((n:ℝ)+1)*a+a by ring,Real.sin_add]
    ring

theorem scalar (a : ℝ) (x : ℤ) (n : ℕ) :
    V (2*Real.cos (2*a)) (-1) (x.natAbs*(n+1)) =
      2*Real.cos (2*(n+1:ℝ)*(x*a)) := by
  rw [cosine]
  rcases le_or_gt 0 x with h|h
  · have e : (x.natAbs:ℝ) = x := by rw [← Int.cast_natCast,Int.natAbs_of_nonneg h]
    push_cast;rw [e];congr 2;ring
  · have e : (x.natAbs:ℝ) = -x := by rw [← Int.cast_natCast,(show (x.natAbs:ℤ) = -x by omega),Int.cast_neg]
    push_cast
    rw [e,show - (x:ℝ)*(n+1)*(2*a) = -(2*(n+1:ℝ)*(x*a)) by ring,Real.cos_neg]

def S (m j : ℕ) (x : ℤ) := Real.sin (x*ang m j)

theorem identity (m j : ℕ) (x : ℤ) (o : Odd u) :
    value (trace m j) x u * S m j x = S m j (x*u) := by
  have ho := Int.odd_iff.mp o
  have e : (2:ℝ)*(u.natAbs/2:ℕ)+1 = (u.natAbs:ℝ) := by
    exact_mod_cast (show 2*(u.natAbs/2)+1=u.natAbs by omega)
  unfold value trace S
  simp only [scalar]
  rw [mul_assoc,sum_sin,e,Int.cast_mul]
  rcases lt_or_ge u 0 with h|h
  · have a : (u.natAbs:ℝ) = -u := by rw [← Int.cast_natCast,(show (u.natAbs:ℤ) = -u by omega),Int.cast_neg]
    rw [a,Int.sign_eq_neg_one_of_neg h,neg_mul,Real.sin_neg,Int.cast_neg,Int.cast_one,
      neg_one_mul,neg_neg,← mul_assoc,mul_comm (u:ℝ)]
  · have a : (u.natAbs:ℝ) = u := by rw [← Int.cast_natCast,Int.natAbs_of_nonneg h]
    rw [a,Int.sign_eq_one_of_pos (by omega),Int.cast_one,one_mul,← mul_assoc,mul_comm (u:ℝ)]

def tone (r : ℝ) : ZMod 2 := ↑(neg r)

theorem tone_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : tone (a*b) = tone a + tone b := by
  rcases lt_or_gt_of_ne ha with h|h <;> rcases lt_or_gt_of_ne hb with g|g <;>
    simp [tone,neg,mul_neg_iff,h,g,h.not_gt,g.not_gt] ; decide

theorem sine (hm : 3<m) (hj : j ∈ places m) (nx : ¬(m:ℤ) ∣ x) :
    S m j x ≠ 0 ∧ tone (S m j x) = term m x j := by
  have mp : 0<(m:ℤ) := by omega
  have mp' : 0<(m:ℝ) := by exact_mod_cast mp
  have co : IsCoprime (m:ℤ) (j:ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa only [Int.gcd,Int.natAbs_natCast] using (mem_filter.mp hj).2.1.gcd_eq_one
  have nd : ¬(m:ℤ) ∣ x*j := fun d => nx (co.dvd_of_dvd_mul_right d)
  let l := x*j/(m:ℤ)
  let r := x*j%(m:ℤ)
  have a : 0<(r:ℝ) := by exact_mod_cast (Int.emod_pos_of_not_dvd nd).resolve_left mp.ne'
  have b : (r:ℝ)<m := by exact_mod_cast Int.emod_lt_of_pos (x*j) mp
  have s : 0<Real.sin ((r:ℝ)*π/m) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by rw [div_lt_iff₀ mp',mul_comm π];exact mul_lt_mul_of_pos_right b Real.pi_pos)
  have eq : S m j x = (-1:ℝ)^l * Real.sin ((r:ℝ)*π/m) := by
    have e : (m:ℝ)*l+r=(x:ℝ)*j := by exact_mod_cast Int.mul_ediv_add_emod (x*j) m
    rw [S,ang,← Real.sin_add_int_mul_pi]
    congr 1
    field_simp
    linear_combination -e
  rw [eq]
  change _ ∧ _ = (l:ZMod 2)
  by_cases t : Even l
  · have z : (l:ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (even_iff_two_dvd.mp t)
    rw [t.neg_one_zpow,one_mul,z]
    exact ⟨s.ne',by simp [tone,neg,s.not_gt]⟩
  · have z : (l:ZMod 2) ≠ 0 := fun h => t (even_iff_two_dvd.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
    have one : ∀ a : ZMod 2, a ≠ 0 → a=1 := by decide
    rw [(Int.not_even_iff_odd.mp t).neg_one_zpow,neg_one_mul,one _ z]
    exact ⟨neg_ne_zero.mpr s.ne',by simp [tone,neg,s]⟩

theorem cop (h : u.natAbs.Coprime m) : IsCoprime u (m:ℤ) := by
  simpa only [Int.isCoprime_iff_gcd_eq_one,Int.gcd,Int.natAbs_natCast] using h.gcd_eq_one

theorem nondiv (nx : ¬(m:ℤ) ∣ x) (cu : u.natAbs.Coprime m) : ¬ (m:ℤ) ∣ x*u :=
  fun d => nx ((cop cu).symm.dvd_of_dvd_mul_right d)

theorem half_nondiv (nx : ¬(m:ℤ) ∣ x) (o : Odd m) :
    ¬(m:ℤ) ∣ x*↑((m+1)/2) := by
  intro d
  have e : 2*(↑((m+1)/2):ℤ) = (m:ℤ)+1 := by rw [Nat.odd_iff] at o;omega
  obtain ⟨a,h⟩ := d
  apply nx
  exact ⟨2*a-x,by linear_combination 2*h - x*e⟩

theorem signs (hm : 3<m) (hj : j ∈ places m) (nx : ¬(m:ℤ) ∣ x) (ou : Odd u)
    (cu : u.natAbs.Coprime m) :
    value (trace m j) x u ≠ 0 ∧ tone (value (trace m j) x u) = unitBit m x u j := by
  have a := sine hm hj nx
  have b := sine hm hj (nondiv nx cu)
  rw [← identity m j x ou] at b
  have c := (mul_ne_zero_iff.mp b.1).1
  rw [tone_mul c a.1,a.2] at b
  refine ⟨c,?_⟩
  rw [unitBit,← b.2,add_assoc,show ∀ v : ZMod 2, v+v=0 by decide,add_zero]

theorem inverse (ou : Odd u) (cu : u.natAbs.Coprime m) :
    ∃ v : ℤ, Odd v ∧ ∃ a : ℤ, u*v = 1+2*m*a := by
  have c : IsCoprime u 2 := by
    obtain ⟨b,h⟩ := ou
    exact ⟨1,-b,by rw [h];ring⟩
  obtain ⟨v,a,h⟩ := c.mul_right (cop cu)
  refine ⟨v,?_, -a,by linear_combination h⟩
  by_contra e
  obtain ⟨b,hb⟩ := Int.not_odd_iff_even.mp e
  rw [hb] at h
  have q : 2 ∣ (1:ℤ) := ⟨b*u+a*m,by linear_combination -h⟩
  contradiction

theorem inv_value (hm : 3<m) (hj : j ∈ places m) (nx : ¬(m:ℤ) ∣ x)
    (ou : Odd u) {v a : ℤ} (ov : Odd v) (e : u*v = 1+2*m*a) :
    value (trace m j) x u * value (trace m j) (x*u) v = 1 := by
  apply mul_right_cancel₀ (sine hm hj nx).1
  rw [mul_comm (value _ x u),mul_assoc,identity m j x ou,identity m j (x*u) ov,one_mul,
    mul_assoc,e,S,S]
  have mp : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m≠0)
  rw [show ((↑(x*(1+2*(m:ℤ)*a)) : ℝ)*ang m j) =
      x*ang m j + (↑(x*a*j) : ℝ)*(2*π) by
    unfold ang;push_cast;field_simp]
  exact Real.sin_add_int_mul_two_pi _ _

end FirstPrimes.SineUnit
