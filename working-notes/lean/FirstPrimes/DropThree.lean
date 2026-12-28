import FirstPrimes.SignAudit

/-! Removing a single factor of 3 in the signed floor law. -/
namespace FirstPrimes.DropThree
open FirstPrimes.SignAudit FirstPrimes.ResidueMoves Finset

variable {m q d : ℕ} {x u : ℤ}

def wide (m : ℕ) := (range (3*m)).filter (fun j => m.Coprime j ∧ m<2*j ∧ 2*j<3*m)
def term (m : ℕ) (x : ℤ) (j : ℕ) : ZMod 2 := ↑(x*↑j/(m:ℤ))

theorem reflect (hm : 1<m) (nx : ¬(m:ℤ) ∣ x) (j : ℕ) (hj : j ∈ wide m) :
    term m x j + term m x (2*m-j) = 1 := by
  obtain ⟨_,c,_,t⟩ := mem_filter.mp hj
  have nd : ¬(m:ℤ) ∣ x*(j:ℤ) := fun h => nx (c.isCoprime.dvd_of_dvd_mul_right h)
  have h : (0:ℤ)<m := by omega
  unfold term
  rw [Nat.cast_sub (by omega : j≤2*m),Nat.cast_mul,Nat.cast_ofNat,
    show x*(2*(m:ℤ)-j) = -(x*j)+m*(2*x) by ring,Int.add_mul_ediv_left _ _ h.ne',
    Int.neg_ediv,if_neg nd,Int.sign_eq_one_of_pos h]
  push_cast
  rw [show (2:ZMod 2) = 0 by decide]
  calc
    _ = (-1:ZMod 2) := by ring
    _ = 1 := by decide

theorem cancel (hm : 1<m) (nx : ¬(m:ℤ) ∣ x) (cu : u.natAbs.Coprime m) :
    ∑ j ∈ wide m, (term m (x*u) j + term m x j) = 0 := by
  have nd : ¬ (m:ℤ) ∣ x*u := by
    intro div
    apply nx
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_mul] at div
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact cu.symm.dvd_of_dvd_mul_right div
  apply sum_involution (fun j _ => 2*m-j)
  · intro j hj
    rw [add_add_add_comm,reflect hm nd j hj,reflect hm nx j hj];decide
  · intro j hj _ eq
    have hj' := (mem_filter.mp hj).2.1
    rw [show j=m by omega] at hj'
    simp at hj'
    omega
  · intro j hj
    obtain ⟨_,c,l,r⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_,by omega,by omega⟩
    have t : (↑(2*m-j:ℕ):ℤ) ≡ -(j:ℤ) [ZMOD (m:ℤ)] := by
      rw [Int.modEq_iff_dvd,Nat.cast_sub (by omega : j≤2*m)]
      push_cast
      exact ⟨-2,by ring⟩
    have e := gcd_eq t
    simp only [Int.natAbs_natCast,Int.natAbs_neg] at e
    exact Nat.coprime_comm.mp (Nat.coprime_iff_gcd_eq_one.mpr (e.trans c.symm.gcd_eq_one))
  · intro j hj
    have := (mem_filter.mp hj).2.2.2
    omega

theorem split (no : ¬3 ∣ m) (x : ℤ) :
    interval (3*m) (3*x) + interval m (3*x) = ∑ j ∈ wide m, term m x j := by
  rw [← sum_filter_add_sum_filter_not (wide m) (fun j => 3 ∣ j),add_comm]
  unfold interval
  rw [Int.cast_sum,Int.cast_sum]
  congr 1
  · refine sum_bij (fun i _ => 3*i) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨_,c,l,r⟩ := mem_filter.mp hj
      have := (Nat.prime_three.coprime_iff_not_dvd.mpr no).symm
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),
        this.mul_right c,by dsimp;omega,by dsimp;omega⟩,dvd_mul_right _ _⟩
    · intro i _ j _ eq;dsimp at eq;omega
    · intro j hj
      obtain ⟨s,⟨i,rfl⟩⟩ := mem_filter.mp hj
      obtain ⟨_,c,l,r⟩ := mem_filter.mp s
      exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),(Nat.coprime_mul_iff_right.mp c).2,
        by omega,by omega⟩,rfl⟩
    · intro i _
      unfold term
      push_cast
      rw [show 3*x*(i:ℤ) = x*(3*i) by ring]
  · apply sum_congr
    · ext j
      simp only [wide,mem_filter,mem_range,Nat.coprime_mul_iff_left,
        Nat.prime_three.coprime_iff_not_dvd]
      omega
    · intro i _
      unfold term
      push_cast
      rw [mul_assoc,Int.mul_ediv_mul_of_pos _ _ (by decide : (0:ℤ)<3)]

theorem descend (hm : 1<m) (no : ¬3 ∣ m) (nx : ¬(m:ℤ) ∣ x) (cu : u.natAbs.Coprime m) :
    interval (3*m) (3*x*u) + interval (3*m) (3*x) =
    interval m (3*x*u) + interval m (3*x) := by
  have h := cancel hm nx cu
  rw [sum_add_distrib,← split no,← split no] at h
  rw [mul_assoc]
  exact (by decide +kernel : ∀ a b c d : ZMod 2, a+b+(c+d) = 0 → a+c=b+d) _ _ _ _ h

theorem periodic (hm : 1<m) {y : ℤ} (eq : x ≡ y [ZMOD 2*(m:ℤ)]) :
    interval m x = interval m y := by
  obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp eq
  unfold interval
  rw [Int.cast_sum,Int.cast_sum]
  apply sum_congr rfl
  intro j _
  have t : y*j = x*j+(m:ℤ)*(2*b*j) := by rw [show y=x+2*m*b by linarith];ring
  rw [t,Int.add_mul_ediv_left _ _ (by omega : (m:ℤ) ≠ 0)]
  push_cast
  simp [show (2:ZMod 2)=0 by decide]

theorem lift_arg (no : ¬3 ∣ m) (a : ℤ) (b : ℕ) :
    ∃ y : ℤ, a ≡ y [ZMOD 2*(m:ℤ)] ∧ y%3=b%3 := by
  have t : ¬(3:ℤ) ∣ (m:ℤ) := by exact_mod_cast no
  by_cases h : a%3=b%3
  · exact ⟨a,Int.ModEq.refl _,h⟩
  by_cases k : (a+2*m)%3=b%3
  · exact ⟨a+2*m,Int.modEq_iff_dvd.mpr ⟨1,by ring⟩,k⟩
  refine ⟨a-2*m,Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩,?_⟩
  rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with r|r|r <;>
    rcases (show m%3=1 ∨ m%3=2 by omega) with s|s <;> omega

theorem reduce [Fact q.Prime] (hm : 1<m) (no : ¬3 ∣ m) (dq : q ∣ m) (dd : d ∣ m)
    {e : ZMod 2} (h : SignLaw (3*m) (3*d) q e) : SignLaw m d q e := by
  intro x u ox nx ou cu
  obtain ⟨y,ey,ry⟩ := lift_arg no x 0
  obtain ⟨v,ev,rv⟩ := lift_arg no u 1
  have oc {a b : ℤ} (eq : a ≡ b [ZMOD 2*(m:ℤ)]) (o : Odd a) : Odd b := by
    rw [Int.odd_iff] at *
    exact Eq.trans (eq.of_dvd (dvd_mul_right (2:ℤ) (m:ℤ))).symm o
  have ym := ey.of_dvd (dvd_mul_left (m:ℤ) 2)
  have vm := ev.of_dvd (dvd_mul_left (m:ℤ) 2)
  have cv : v.natAbs.Coprime m := (gcd_eq vm).symm.trans cu.gcd_eq_one
  have cv3 : v.natAbs.Coprime (3*m) := by
    refine Nat.coprime_mul_iff_right.mpr ⟨(Nat.prime_three.coprime_iff_not_dvd.mpr ?_).symm,cv⟩
    rw [← Int.natCast_dvd];omega
  have ny : ¬ (m:ℤ) ∣ y := mt (div_iff (dvd_refl m) ym).mpr nx
  have ny' : ¬ (↑(3*m:ℕ):ℤ) ∣ y :=
    fun f => ny (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left m 3)) f)
  have hd : (d:ℤ) ∣ x ↔ (↑(3*d:ℕ):ℤ) ∣ y := by
    rw [div_iff dd ym,Nat.cast_mul]
    have cd := (Nat.prime_three.coprime_iff_not_dvd.mpr
      (fun l => no (dvd_trans l dd))).isCoprime
    exact ⟨fun dv => cd.mul_dvd (by omega) dv,fun dv => dvd_trans (dvd_mul_left _ _) dv⟩
  have eqv := (ZMod.intCast_eq_intCast_iff u v q).mpr
    (vm.of_dvd (Int.natCast_dvd_natCast.mpr dq))
  have r := h y v (oc ey ox) ny' (oc ev ou) cv3
  rw [periodic hm (ey.mul ev),periodic hm ey,eqv]
  simp only [hd]
  rw [← r]
  obtain ⟨g,rfl⟩ : (3:ℤ) ∣ y := by omega
  exact (descend hm no (fun l => ny (dvd_mul_of_dvd_right l _)) cv).symm

end FirstPrimes.DropThree
