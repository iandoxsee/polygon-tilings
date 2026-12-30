import DivisorLevels
/-! Project signed differences so that complete periods vanish over the integers.
The parity is unchanged if the difference is replaced by a sum. -/
namespace FirstPrimes.DivisorLevels
open Finset ArithmeticFunction

def folded (d x : ℕ) : ℕ := min (x%d) (d-x%d)
def delta (d u v j : ℕ) : ℤ := (folded d (u*j):ℤ) - folded d (v*j)
def unrestricted (d u v t : ℕ) : ℤ := ∑ j ∈ Icc 1 t, delta d u v j
def restricted (N d u v t : ℕ) : ℤ := cut N t (delta d u v)

lemma parity (d u v j : ℕ) :
    delta d u v j % 2 = ((folded d (u*j):ℤ) + folded d (v*j)) % 2 := by
  unfold delta
  omega

lemma scale (g d x : ℕ) : folded (g*d) (g*x) = g*folded d x := by
  unfold folded
  rw [Nat.mul_mod_mul_left,←Nat.mul_sub]
  rcases le_total (x%d) (d-x%d) with a|a
  · rw [min_eq_left a,min_eq_left (Nat.mul_le_mul_left _ a)]
  · rw [min_eq_right a,min_eq_right (Nat.mul_le_mul_left _ a)]

lemma shrink {g d h : ℕ} (gd : g∣d) (gh : g∣h) (u v j : ℕ) :
    delta d u v (h*j)=g*delta (d/g) (u*(h/g)) (v*(h/g)) j := by
  have L (a : ℕ) : folded d (a*(h*j)) = g*folded (d/g) (a*(h/g)*j) := by
    rw [←scale,Nat.mul_div_cancel' gd]
    have eq : g*(a*(h/g)*j)=a*(h*j) := by
      rw [←mul_assoc,mul_left_comm g a, Nat.mul_div_cancel' gh,mul_assoc]
    rw [eq]
  unfold delta
  rw [L,L,Nat.cast_mul,Nat.cast_mul,mul_sub]

lemma divide_level {d h : ℕ} (hd : h∣d) (hp : 0<h) (u v j : ℕ) :
    delta d u v (h*j)=h*delta (d/h) u v j := by
  rw [shrink hd (dvd_refl h),Nat.div_self hp,mul_one,mul_one]

theorem full_projection {N : ℕ} (hn : 0<N) (d u v t : ℕ) :
    restricted N d u v t =
    ∑ h ∈ N.divisors, moebius h * (d.gcd h:ℤ) *
       unrestricted (d/d.gcd h) (u*(h/d.gcd h)) (v*(h/d.gcd h)) (t/h) := by
  unfold restricted
  rw [full hn]
  apply sum_congr rfl
  intro h _
  unfold unrestricted
  rw [mul_assoc]
  apply congrArg (fun b => moebius h * b)
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  exact shrink (Nat.gcd_dvd_left d h) (Nat.gcd_dvd_right d h) u v i

theorem top_projection {N : ℕ} (hn : 0<N) (u v t : ℕ) :
    restricted N N u v t =
    ∑ h ∈ N.divisors, moebius h * (h:ℤ) * unrestricted (N/h) u v (t/h) := by
  unfold restricted
  rw [full hn]
  apply sum_congr rfl
  intro h hh
  unfold unrestricted
  rw [mul_assoc]
  apply congrArg (fun b => moebius h * b)
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  exact divide_level (Nat.dvd_of_mem_divisors hh) (Nat.pos_of_mem_divisors hh) u v i

theorem level_projection {m : ℕ} (hm : 0<m) (d u v t : ℕ) :
    restricted (d*m) d u v t =
    ∑ h ∈ m.divisors, if d.Coprime h then
       moebius h * restricted d d (u*h) (v*h) (t/h) else 0 := by
  unfold restricted
  rw [project hm]
  unfold delta
  simp only [mul_assoc]

theorem remove_level {q : ℕ} (hq : q.Prime) (d u v t : ℕ) :
    restricted (d*q) d u v t =
    restricted d d u v t -
      (if d.Coprime q then restricted d d (u*q) (v*q) (t/q) else 0) := by
  unfold restricted
  rw [remove_prime hq]
  unfold delta
  simp only [mul_assoc]
end FirstPrimes.DivisorLevels
