import SignPeriods
/-! At the distinguished third and sixth cuts, projection only permutes
multipliers and changes a sign. A residual multiple of three gives zero. -/
namespace FirstPrimes.DivisorLevels
open ArithmeticFunction Finset

lemma reduce_fraction {d u v : ℕ} (pos : 0<d) (cu : d.Coprime u) (cv : d.Coprime v)
    (n z : ℕ) (hz : 0<z) :
    restricted d d u v (d*n/z)=restricted d d u v (d*(n%z)/z) := by
  have H : d*n/z = d*(n%z)/z + d*(n/z) := by
    have a : d*n=d*(n%z)+z*(d*(n/z)) := by
      rw [mul_left_comm z d,←mul_add,Nat.mod_add_div]
    rw [a,Nat.add_mul_div_left _ _ hz]
  rw [H,reduce_period pos cu cv,Nat.add_mul_mod_self_left,←reduce_period pos cu cv]

lemma reflected_third {d u v : ℕ} (large : 3<d) (cu : d.Coprime u) (cv : d.Coprime v) :
    restricted d d u v (d*2/3)= -restricted d d u v (d/3) := by
  have z := reflected (show d/3<d by omega) cu cv
  by_cases a : d%3=0
  · have dvd : d/3 ∣ d := Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero a)
    have bad : ¬d.Coprime (d/3) :=
      fun b => (show d/3≠1 by omega) (b.symm.eq_one_of_dvd dvd)
    have zero : pair d u v (d/3)=0 := by simp [pair,atom,bad]
    have lo : restricted d d u v (d/3)=restricted d d u v (d/3-1) := by
      rw [as_range,as_range,show d/3-1+1=d/3 by omega,sum_range_succ,zero,add_zero]
    rw [lo,show d*2/3=d-1-(d/3-1) by omega]
    exact reflected (by omega) cu cv
  · rw [show d*2/3=d-1-d/3 by omega,z]

def sign (z n : ℕ) : ℤ := if n%z=1 then 1 else if n%z=z-1 then -1 else 0

theorem third {d u v : ℕ} (large : 3<d) (cu : d.Coprime u) (cv : d.Coprime v)
    (n : ℕ) : restricted d d u v (d*n/3)=sign 3 n * restricted d d u v (d/3) := by
  rw [reduce_fraction (by omega) cu cv n 3 (by decide)]
  unfold sign
  have a : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases a with e|e|e <;> rw [e]
  · simp [restricted,cut]
  · simp
  · rw [reflected_third large cu cv]; simp

theorem sixth {d u v n : ℕ} (odd : d%2=1) (cu : d.Coprime u) (cv : d.Coprime v)
    (hn : n%2=1) : restricted d d u v (d*n/6)=sign 6 n * restricted d d u v (d/6) := by
  rw [reduce_fraction (by omega) cu cv n 6 (by decide)]
  unfold sign
  have a : n%6=1 ∨ n%6=3 ∨ n%6=5 := by omega
  rcases a with e|e|e <;> rw [e]
  · simp
  · rw [show d*3/6=d/2 by omega,mid_zero odd cu cv]; simp
  · rw [show d*5/6=d-1-d/6 by omega,reflected (by omega) cu cv]; simp

lemma quotient_cut {m h : ℕ} (a : h∣m) (d z : ℕ) : d*m/z/h=d*(m/h)/z := by
  rw [←Nat.mul_div_assoc d a,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm z h]

lemma residual_odd {m h : ℕ} (odd : m%2=1) (a : h∣m) : m/h%2=1 :=
  Nat.odd_iff.mp ((Nat.odd_iff.mpr odd).of_dvd_nat (Nat.div_dvd_of_dvd a))

theorem projected_half {d m u v : ℕ} (odd : d%2=1) (om : m%2=1)
    (cu : d.Coprime u) (cv : d.Coprime v) : restricted (d*m) d u v (d*m/2)=0 := by
  rw [level_projection (by omega)]
  apply sum_eq_zero
  intro h hh
  by_cases a : d.Coprime h
  · have cu' := Nat.coprime_mul_iff_right.mpr ⟨cu,a⟩
    have cv' := Nat.coprime_mul_iff_right.mpr ⟨cv,a⟩
    have b := Nat.dvd_of_mem_divisors hh
    rw [if_pos a, quotient_cut b,reduce_fraction (by omega) cu' cv' _ 2 (by decide),
       residual_odd om b,mul_one,mid_zero odd cu' cv',mul_zero]
  · exact if_neg a

theorem project_reference {d m u v z : ℕ} (large : 3<d) (odd : d%2=1) (om : m%2=1)
    (cu : d.Coprime u) (cv : d.Coprime v) (choice : z=3 ∨ z=6) :
    restricted (d*m) d u v (d*m/z) =
      ∑ h ∈ m.divisors, if d.Coprime h then
         moebius h * (sign z (m/h) * restricted d d (u*h) (v*h) (d/z)) else 0 := by
  rw [level_projection (by omega)]
  apply sum_congr rfl
  intro h hh
  split
  · rename_i a
    have cu' := Nat.coprime_mul_iff_right.mpr ⟨cu,a⟩
    have cv' := Nat.coprime_mul_iff_right.mpr ⟨cv,a⟩
    have b := Nat.dvd_of_mem_divisors hh
    rw [quotient_cut b]
    rcases choice with rfl|rfl
    · rw [third large cu' cv']
    · rw [sixth odd cu' cv' (residual_odd om b)]
  · rfl

lemma missing_three {n z : ℕ} (h : 3∣n) (hn : n%2=1) (choice : z=3 ∨ z=6) :
    sign z n=0 := by
  unfold sign
  rcases choice with rfl|rfl <;> split_ifs <;> omega
end FirstPrimes.DivisorLevels
