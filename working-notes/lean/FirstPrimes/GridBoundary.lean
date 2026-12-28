import FirstPrimes.FinitePath
import FirstPrimes.Eleven

namespace FirstPrimes.GridBoundary
open FirstPrimes.FinitePath FirstPrimes.SawMove FirstPrimes.TripleLift Finset

def S (n : ℕ) (a b : ℤ) : ℚ :=
  ∑ j ∈ range n, A (a*(j/(n:ℚ))) * A (b*(j/(n:ℚ)))

theorem d_eq (n : ℕ) (a b : ℤ) : D n a b = n*S n a b := rfl

theorem saw_eq (n j : ℕ) (hn : 0 < n) : saw n j = A (j/(n:ℚ)) := by
  have f : Int.fract (j/(n:ℚ)) = (↑(j%n):ℚ)/n := by
    have e : Int.fract (j/(n:ℚ)) = Int.fract ((↑(j%n):ℚ)/n) := by
      refine Int.fract_eq_fract.mpr ⟨Int.ofNat (j/n),?_⟩
      have hn' : (0:ℚ) < n := by exact_mod_cast hn
      have eq := congrArg (fun x : ℕ => (x:ℚ)) (Nat.mod_add_div j n)
      simp only [Int.ofNat_eq_natCast,Int.cast_natCast,Nat.cast_add,Nat.cast_mul] at *
      field_simp
      linarith
    have hn' : (0:ℚ) < n := by exact_mod_cast hn
    rw [e,Int.fract_eq_self.mpr ⟨by positivity,(div_lt_iff₀ hn').mpr
        (by rw [one_mul];exact_mod_cast Nat.mod_lt j hn)⟩]
  rw [saw,A,f]
  by_cases z : j%n = 0
  · simp [z]
  · have hn' : (0:ℚ) < n := by exact_mod_cast hn
    have ne : (↑(j%n):ℚ) ≠ 0 := by exact_mod_cast z
    rw [if_neg z,if_neg (div_ne_zero ne hn'.ne'),add_zero]

theorem sample_hit (r n M : ℕ) (hn : 0 < n) (size : M = n*r) (f : ℕ → ℚ) :
    (∑ i : Fin M, hit n i.val * f i.val) = ∑ j ∈ range r, f (n*j) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => hit n j * f j)]
  simp only [hit,ite_mul,one_mul,zero_mul,← sum_filter]
  symm
  refine sum_bij (fun i _ => n*i) ?_ (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hn h) ?_
    (fun _ _ => rfl)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (by rw [size]; exact (Nat.mul_lt_mul_left hn).mpr (mem_range.mp hi)),Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)⟩
  · intro j hj
    obtain ⟨lt,hj⟩ := mem_filter.mp hj
    obtain ⟨i,rfl⟩ := Nat.dvd_of_mod_eq_zero hj
    rw [mem_range,size,Nat.mul_lt_mul_left hn] at lt
    exact ⟨i,mem_range.mpr lt,rfl⟩

theorem boundary (r s t M : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (size : M = r*s*t) :
    (∑ i : Fin M, hit (s*t) i.val * (saw (t*r) i.val * saw (r*s) i.val)) =
    S r s t := by
  rw [sample_hit r (s*t) M (by positivity) (by rw [size];ring)
    (fun j => saw (t*r) j * saw (r*s) j)]
  have a : (0:ℚ) < r := by exact_mod_cast hr
  have b : (0:ℚ) < s := by exact_mod_cast hs
  have c : (0:ℚ) < t := by exact_mod_cast ht
  unfold S
  apply sum_congr rfl
  intro i _
  rw [saw_eq _ _ (by positivity),saw_eq _ _ (by positivity)]
  push_cast
  congr 2 <;> field_simp

theorem triple (r s t M : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (size : M = r*s*t) (co : r.Coprime s) :
    (∑ i : Fin M, hit (s*t) i.val * hit (t*r) i.val * hit (r*s) i.val) = 1 := by
  simp only [mul_assoc]
  rw [sample_hit r (s*t) M (by positivity) (by rw [size];ring)
    (fun j => hit (t*r) j * hit (r*s) j)]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hr)]
  · simp [hit]
  intro j hj ne
  have n : (s*t*j)%(t*r) ≠ 0 := by
    intro e
    have d := Nat.dvd_of_mod_eq_zero e
    rw [mul_comm s t,mul_assoc] at d
    have dv := co.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left ht d)
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ne) (mem_range.mp hj) dv
  simp [hit,n]

end FirstPrimes.GridBoundary
