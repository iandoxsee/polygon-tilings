import FoldedLevels
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card

/-! Complete periods, reflection and the half-prefix identity. -/
namespace FirstPrimes.DivisorLevels
open Finset

def atom (d u j : ℕ) : ℤ := if d.Coprime j then folded d (u*j) else 0
def pair (d u v j : ℕ) := atom d u j - atom d v j

lemma atom_zero (d u : ℕ) : atom d u 0=0 := by simp [atom,folded]

lemma atom_mod (d u j : ℕ) : atom d u (j%d)=atom d u j := by
  have h : d.Coprime (j%d) ↔ d.Coprime j := by
    show Nat.gcd d (j%d)=1 ↔ Nat.gcd d j=1
    rw [Nat.gcd_rec d j,Nat.gcd_comm d]
  simp only [atom,h,folded,Nat.mul_mod_mod]

lemma atom_perm {d u : ℕ} (cop : d.Coprime u) (j : ℕ) :
    atom d u j=atom d 1 ((u*j)%d) := by
  rw [atom_mod]
  unfold atom
  rw [one_mul]
  simp only [Nat.coprime_mul_iff_right,and_iff_right cop]

lemma permuted_sum {d u : ℕ} (pos : 0<d) (cop : d.Coprime u) :
    (∑ j∈range d,atom d u j)=∑ j∈range d,atom d 1 j := by
  let g (i : ℕ) := (u*i)%d
  have h (i : ℕ) : g i ∈ range d := mem_range.mpr (Nat.mod_lt _ pos)
  have inj (i j : ℕ) (hi : i ∈ range d) (hj : j ∈ range d) (e : g i=g j) : i=j := by
    have a : u*i ≡ u*j [MOD d] := e
    exact (Nat.ModEq.cancel_left_of_coprime cop a).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  apply sum_bij (fun i _ => g i)
  · exact fun i _ => h i
  · exact fun i hi j hj => inj i j hi hj
  · intro b hb
    obtain ⟨a,ha,e⟩ := surj_on_of_inj_on_of_card_le
      (s:=range d) (t:=range d) (fun i _ => g i)
      (fun i _ => h i) inj le_rfl b hb
    exact ⟨a,ha,e.symm⟩
  · exact fun i _ => atom_perm cop i

lemma complete_period {d u v : ℕ} (pos : 0<d) (cu : d.Coprime u) (cv : d.Coprime v) :
    ∑ j∈range d, pair d u v j=0 := by
  unfold pair
  rw [sum_sub_distrib,permuted_sum pos cu,permuted_sum pos cv,sub_self]

lemma fold_reflect {d x y : ℕ} (pos : 0<d) (h : d ∣ x+y) : folded d x=folded d y := by
  have a := Nat.mod_lt x pos
  have b := Nat.mod_lt y pos
  have z := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod] at z
  unfold folded
  by_cases w : x%d+y%d<d
  · rw [Nat.mod_eq_of_lt w] at z
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at z
  omega

lemma atom_reflect {d : ℕ} (pos : 0<d) (u j : ℕ) (hj : j≤d) :
    atom d u (d-j)=atom d u j := by
  have h : d.Coprime (d-j) ↔ d.Coprime j := by
    have a := Nat.coprime_sub_self_left (show d-j ≤ d by omega)
    rw [Nat.sub_sub_self hj, Nat.coprime_sub_self_right hj, Nat.coprime_comm] at a
    exact a.symm
  have a : d ∣ u*(d-j)+u*j := by
    rw [←mul_add,Nat.sub_add_cancel hj]
    exact dvd_mul_left _ _
  simp only [atom,h,fold_reflect pos a]

lemma as_range (d u v t : ℕ) :
    restricted d d u v t=∑ i∈range (t+1),pair d u v i := by
  have a : range (t+1) = Icc 0 t := by ext; simp; omega
  have b : Ioc 0 t = Icc 1 t := by ext; simp; omega
  rw [a,Icc_eq_cons_Ioc (Nat.zero_le t),sum_cons,b]
  have h : pair d u v 0=0 := by rw [pair,atom_zero,atom_zero,sub_self]
  rw [h,zero_add]
  unfold restricted cut
  apply sum_congr rfl
  intro i _
  unfold pair atom delta
  split <;> simp

theorem add_period {d u v : ℕ} (pos : 0<d) (cu : d.Coprime u) (cv : d.Coprime v) (t : ℕ) :
    restricted d d u v (d+t)=restricted d d u v t := by
  rw [as_range,as_range,add_assoc,sum_range_add,complete_period pos cu cv,zero_add]
  apply sum_congr rfl
  intro i _
  unfold pair
  have a (w : ℕ) : atom d w (d+i)=atom d w i := by
    rw [←atom_mod d w (d+i),add_comm d,Nat.add_mod_right,atom_mod]
  rw [a,a]

theorem reduce_period {d u v : ℕ} (pos : 0<d) (cu : d.Coprime u) (cv : d.Coprime v) (t : ℕ) :
    restricted d d u v t=restricted d d u v (t%d) := by
  have h (a : ℕ) : restricted d d u v (d*a+t%d)=restricted d d u v (t%d) := by
    induction a with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,add_comm (d*n),add_assoc,add_period pos cu cv,ih]
  have b := h (t/d)
  rw [Nat.div_add_mod] at b
  exact b

theorem reflected {d u v t : ℕ} (ht : t<d) (cu : d.Coprime u) (cv : d.Coprime v) :
    restricted d d u v (d-1-t) = -restricted d d u v t := by
  have pos : 0<d := by omega
  have e := complete_period pos cu cv
  have s := sum_range_add (pair d u v) (d-t) t
  rw [Nat.sub_add_cancel ht.le,e] at s
  have z : (∑ i∈range t,pair d u v (d-t+i))=restricted d d u v t := by
    rw [as_range,sum_range_succ',pair,atom_zero,atom_zero,sub_self,add_zero]
    rw [←sum_range_reflect (fun i => pair d u v (d-t+i)) t]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    have w : d-t+(t-1-i)=d-(i+1) := by omega
    unfold pair
    rw [w,atom_reflect pos u _ (by omega),atom_reflect pos v _ (by omega)]
  rw [z] at s
  rw [as_range d u v (d-1-t),show d-1-t+1=d-t by omega]
  omega

theorem mid_zero {d u v : ℕ} (odd : d%2=1) (cu : d.Coprime u) (cv : d.Coprime v) :
    restricted d d u v (d/2)=0 := by
  have e := reflected (show d/2<d by omega) cu cv
  rw [show d-1-d/2=d/2 by omega] at e
  omega
end FirstPrimes.DivisorLevels
