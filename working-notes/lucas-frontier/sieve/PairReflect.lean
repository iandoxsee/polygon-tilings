import PairCut

/-! The two reflection identities. The offsets for nonunit rows are applied
separately, after recovering those rows from the prime levels. -/
namespace FirstPrimes.PairSpan
variable {d a j x y v : ℕ}

def outside (d a x : ℕ) : Bit := if a < x%d ∧ a < d-x%d then 1 else 0

theorem mirror (od : Odd d) (ha : 2*a<d) (eq : x+y ≡ 0 [MOD d]) :
    rem d (x+a) + rem d (y+a) = outside d a x := by
  have o := Nat.odd_iff.mp od
  have xp := Nat.mod_lt x (by omega : 0<d)
  have yp := Nat.mod_lt y (by omega : 0<d)
  have z : x%d+y%d=0 ∨ x%d+y%d=d := by
    have dv : d ∣ x%d+y%d := Nat.dvd_of_mod_eq_zero (by rw [← Nat.add_mod];exact eq)
    obtain ⟨k,hk⟩ := dv
    rcases k with _|_|k
    · simp at hk;omega
    · simp at hk;omega
    · rw [Nat.mul_succ,Nat.mul_succ] at hk;omega
  have add (r : ℕ) : (r+a)%d=if r%d+a<d then r%d+a else r%d+a-d := by
    rw [← Nat.mod_add_mod]
    have tr := Nat.mod_lt r (by omega : 0<d)
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [rem,rem,← Nat.cast_add,add,add,outside]
  split_ifs <;> first | exact (castParity (y:=0) (by omega)).trans Nat.cast_zero
                      | exact (castParity (y:=1) (by omega)).trans Nat.cast_one

theorem reflect_rows (od : Odd d) (ha : 2*a<d) (hj : 2*j<d) (hv : v<d) :
    (entry a j (d,v+1):Bit) + (entry a j (d,d-v+1):Bit) =
      outside d a (v*j) + outside d j (v*j) := by
  have eq : v*j+(d-v)*j ≡ 0 [MOD d] := by
    rw [← add_mul,Nat.add_sub_of_le hv.le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  rw [entry_rem od (by omega),entry_rem od (by omega),Nat.add_sub_cancel,
      Nat.add_sub_cancel,Nat.succ_mul,Nat.succ_mul]
  linear_combination mirror od ha eq + mirror od hj eq + twice (rem d j) + twice (rem d a)

theorem reflect_columns (od : Odd d) (ha : 2*a<d) (hj : 0<j) (jl : j<d)
    (co : j.Coprime d) (hv : 0<v) (vl : v+1<d) :
    (entry a j (d,v+1):Bit) + (entry a (d-j) (d,v+1):Bit) = outside d a (v*j) := by
  have e (w : ℕ) : w*j+w*(d-j) ≡ 0 [MOD d] := by
    rw [← mul_add,Nat.add_sub_of_le jl.le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have pair (w : ℕ) (hw : 0<w) (wl : w<d) :
      rem d (w*j) + rem d (w*(d-j)) = 1 := by
    have hy : w*j%d≠0 := by
      intro H
      have du := co.symm.dvd_of_dvd_mul_right (show d ∣ w*j from Nat.dvd_of_mod_eq_zero H)
      exact (Nat.not_le.mpr wl) (Nat.le_of_dvd hw du)
    have M := mirror od (a:=0) (by omega) (e w)
    have bl := Nat.mod_lt (w*j) (by omega : 0<d)
    simpa [outside,show 0<w*j%d by omega,show 0<d-w*j%d by omega] using M
  have one := pair 1 (by decide) (by omega)
  simp only [one_mul] at one
  rw [entry_rem od (by omega),entry_rem od (by omega),Nat.add_sub_cancel]
  linear_combination mirror od ha (e v) + pair (v+1) (by omega) vl + one +
    twice (rem d a) + twice 1

#print axioms reflect_rows
#print axioms reflect_columns

open Finset
variable {r s : ℕ}

theorem odd_sum (os : Odd s) (z : Bit) : (∑ _i ∈ range s, z)=z := by
  have one : (s:Bit)=1 := by
    rw [← ZMod.natCast_mod _ 2,Nat.odd_iff.mp os,Nat.cast_one]
  rw [sum_const,card_range,nsmul_eq_mul,one,one_mul]

theorem fiber_rem (hr : 0<r) (os : Odd s) (co : j.Coprime s) (x : ℕ) :
    ∑ i ∈ range s, rem (r*s) (x+r*(i*j)) =
      rem r x + ∑ i ∈ range s, (↑(r*i):Bit) := by
  let g (i : ℕ) := (x/r+i*j)%s
  have hs : 0<s := by obtain ⟨n,hn⟩ := os;omega
  have maps : Set.MapsTo g ↑(range s) ↑(range s) :=
    fun i _ => mem_range.mpr (Nat.mod_lt _ hs)
  have inj : Set.InjOn g ↑(range s) := by
    intro a ha b hb eq
    have h : x/r+a*j ≡ x/r+b*j [MOD s] := eq
    exact (Nat.ModEq.cancel_right_of_coprime co.symm
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) h)).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  conv_rhs => lhs; rw [← odd_sum os (rem r x)]
  rw [← sum_add_distrib]
  apply sum_nbij g (fun _ hi => maps hi) inj (surjOn_of_injOn_of_card_le g maps inj le_rfl)
  intro i _
  rw [rem,Nat.mod_mul,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hr,
    Nat.cast_add]
  rfl

/-- Projecting a whole fiber onto a prime level leaves an offset independent
of u. Discarding the offset would invalidate the nonunit equations. -/
theorem fiber_row (or' : Odd r) (os : Odd s) (co : j.Coprime s)
    (hu : 0<x) (a : ℕ) :
    (∑ i ∈ range s, (entry a j (r*s,x+r*i):Bit)) =
      (entry a j (r,x):Bit) + (rem (r*s) j + rem r j + rem (r*s) a + rem r a) := by
  have hr : 0<r := by obtain ⟨n,hn⟩ := or';omega
  have part (i : ℕ) :
      (entry a j (r*s,x+r*i):Bit) =
        rem (r*s) ((x-1)*j+a+r*(i*j)) + rem (r*s) (x*j+r*(i*j)) +
          rem (r*s) j + rem (r*s) a := by
    rw [entry_rem (or'.mul os) (by omega),show x+r*i-1=x-1+r*i by omega,
      add_mul,add_mul,mul_assoc r i j,add_right_comm _ _ a]
  simp only [part,sum_add_distrib,odd_sum os,fiber_rem hr os co]
  rw [entry_rem or' hu]
  linear_combination twice (∑ i ∈ range s, (↑(r*i):Bit)) -
    twice (rem r j) - twice (rem r a)

#print axioms fiber_row
end FirstPrimes.PairSpan
