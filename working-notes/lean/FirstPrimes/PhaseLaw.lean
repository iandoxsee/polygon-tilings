import FirstPrimes.AdjSymbol
import FirstPrimes.TraceUnits

namespace FirstPrimes.PhaseLaw
open FirstPrimes.IntegralQR FirstPrimes.TraceUnits

def wave (a : ℤ) : ℤ := if a%4<2 then 1 else -1
def base (d u : ℤ) : ℤ := if d%4=3 ∧ u = -1 then -1 else 1

theorem phase {n l : ℕ} {d u : ℤ} (hd : Odd d) (hu : IsUnit u)
    (a : d < 0 ↔ n%2=1) (b : d*u < 0 ↔ l%2=1) :
    jacobiSym u d.natAbs * half n * half l = base d u * wave ((l:ℤ)-n) := by
  have ed := Int.odd_iff.mp hd
  unfold half base wave
  rcases Int.isUnit_iff.mp hu with rfl|rfl
  · rw [jacobiSym.one_left]
    rw [mul_one] at b
    have nn : n%2 = l%2 := by omega
    simp only [show ¬(1:ℤ) = -1 by decide,and_false,if_false,one_mul]
    split_ifs <;> omega
  · rw [mul_neg_one] at b
    rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega))]
    rcases (show d.natAbs%4=1 ∨ d.natAbs%4=3 by omega) with e|e
    · rw [ZMod.χ₄_nat_one_mod_four e];split_ifs <;> omega
    · rw [ZMod.χ₄_nat_three_mod_four e];split_ifs <;> omega

theorem wave_diff (a b c : ℤ) (h : (a-b-2*c)%4=0) :
    wave a * wave b = sign (c : ZMod 2) := by
  have e : (c : ZMod 2) = 0 ↔ 2 ∣ c := ZMod.intCast_zmod_eq_zero_iff_dvd c 2
  unfold wave sign
  simp only [e]
  split_ifs <;> omega

theorem half_sq (n : ℕ) : half n ^ 2 = 1 := by unfold half;split <;> decide

theorem combine {x y X Y a b c d : ℤ} {n m l r : ℕ}
    (yy : y^2=1) (xx' : X^2=1) (yy' : Y^2=1)
    (e : x*half n = y*half m) (f : X*half l = Y*half r)
    (g : a*X = c*x) (h : b*Y = d*y) :
    a*b = (c*half n*half l)*(d*half m*half r) := by
  have k : x*y=half n*half m := by
    calc
      _ = x*half n*(y*half n) := by linear_combination -x*y*half_sq n
      _ = _ := by rw [e];linear_combination half n * half m * yy
  have j : X*Y=half l*half r := by
    calc
      _ = X*half l*(Y*half l) := by linear_combination -X*Y*half_sq l
      _ = _ := by rw [f];linear_combination half l * half r * yy'
  calc
    _ = (a*X)*(b*Y)*(X*Y) := by
      linear_combination -a*b*Y^2*xx' - a*b*yy'
    _ = _ := by rw [g,h,j];linear_combination c*d*half l*half r*k

noncomputable section
open FirstPrimes.Inertia
variable {ι : Type} [Fintype ι]

def neg (x : ℝ) : ℤ := if x<0 then 1 else 0

theorem cast_count (c : ι → ℝ) : (count c:ℤ) = ∑ i, neg (c i) := by
  simp [count,neg]

theorem point (w a b f : ℝ) (hw : w≠0) (ha : 0<a) (hb : b≠0) (hf : f≠0) :
    4 ∣ neg (w*a*f) - neg (w*a) - (neg (w*b*f) - neg (w*b)) - 2*(neg b*neg f) := by
  rcases lt_or_gt_of_ne hw with h|h <;>
    rcases lt_or_gt_of_ne hb with j|j <;> rcases lt_or_gt_of_ne hf with l|l <;>
    norm_num [neg,mul_neg_iff,mul_pos_iff,h,j,l,ha,h.not_gt,j.not_gt,l.not_gt,ha.not_gt]

theorem compare_waves (w a b f : ι → ℝ) (hw : ∀ i, w i ≠ 0) (ha : ∀ i, 0<a i)
    (hb : ∀ i, b i ≠ 0) (hf : ∀ i, f i ≠ 0) :
    wave ((count (fun i => w i*a i*f i):ℤ) - count (fun i => w i*a i)) *
    wave ((count (fun i => w i*b i*f i):ℤ) - count (fun i => w i*b i)) =
    sign (∑ i, (↑(neg (b i)):ZMod 2) * ↑(neg (f i))) := by
  simp only [← Int.cast_mul,← Int.cast_sum]
  apply wave_diff
  rw [Int.emod_eq_zero_of_dvd]
  simp only [cast_count,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => point _ _ _ _ (hw i) (ha i) (hb i) (hf i)

end
end FirstPrimes.PhaseLaw
