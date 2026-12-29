import PairFits
namespace FirstPrimes.PairSpan.Collision
open Finset Recognition
variable {p s a d j x y t v : ℕ}

def quarter (a d : ℕ) := min (a%d) (d-1-a%d) = d/4

theorem quarter_pair (od : Odd d) (ha : quarter a d) (eq : x+y ≡ 0 [MOD d]) :
    rem d (x+a) + rem d (y+a) = outside d (d/4) x := by
  have o := Nat.odd_iff.mp od
  have xp := Nat.mod_lt x (by omega : 0<d)
  have yp := Nat.mod_lt y (by omega : 0<d)
  have ap := Nat.mod_lt a (by omega : 0<d)
  have z : x%d+y%d=0 ∨ x%d+y%d=d := by
    have dv : d ∣ x%d+y%d := Nat.dvd_of_mod_eq_zero (by rw [← Nat.add_mod];exact eq)
    obtain ⟨k,hk⟩ := dv
    rcases k with _|_|k
    · simp at hk;omega
    · simp at hk;omega
    · rw [Nat.mul_succ,Nat.mul_succ] at hk;omega
  have add (r : ℕ) : (r+a)%d=if r%d+a%d<d then r%d+a%d else r%d+a%d-d := by
    rw [Nat.add_mod]
    have tr := Nat.mod_lt r (by omega : 0<d)
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  unfold quarter at ha
  rw [rem,rem,← Nat.cast_add,add,add,outside]
  split_ifs <;> first | exact (castParity (y:=0) (by omega)).trans Nat.cast_zero
                      | exact (castParity (y:=1) (by omega)).trans Nat.cast_one

theorem double_pair (od : Odd d) (x : ℕ) :
    rem d (4*x) + rem d (2*x) = outside d (d/4) x := by
  have o := Nat.odd_iff.mp od
  have xp := Nat.mod_lt x (by omega : 0<d)
  rw [show 4*x=2*(2*x) by omega,← high_rem od,← high_rem od]
  unfold high outside
  rw [← Nat.mul_mod_mod]
  by_cases h : 2*(x%d)<d
  · rw [Nat.mod_eq_of_lt h]
    split_ifs <;> first | omega | decide
  · rw [Nat.mod_eq_sub_mod (by omega : d≤2*(x%d)),Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> first | omega | decide

theorem collision (od : Odd d) (ha : quarter a d) (tt : t<d) (et : t*3 ≡ 1 [MOD d])
    (j : ℕ) :
    (entry a j (d,t+1):Bit) = (entry a j (d,d-t+1):Bit) := by
  have eq : t*j+(d-t)*j ≡ 0 [MOD d] := by
    rw [← add_mul,Nat.add_sub_of_le tt.le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have ej : 3*(t*j) ≡ j [MOD d] := by
    rw [← mul_assoc,mul_comm 3 t]
    simpa using et.mul_right j
  have e1 : (t+1)*j ≡ 4*(t*j) [MOD d] := by
    rw [Nat.succ_mul,show 4*(t*j)=t*j+3*(t*j) by omega]
    exact ej.symm.add_left _
  have e2 : (d-t+1)*j ≡ 2*(t*j) [MOD d] := by
    rw [Nat.succ_mul]
    apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (t*j))
    rw [← add_assoc,show t*j+2*(t*j)=3*(t*j) by omega]
    exact (eq.add_right j).trans (by rw [zero_add];exact ej.symm)
  rw [entry_rem od (by omega),entry_rem od (by omega),Nat.add_sub_cancel,Nat.add_sub_cancel,
      rem_eq e1,rem_eq e2]
  linear_combination quarter_pair od ha eq - double_pair od (t*j) +
    twice (rem d (4*(t*j))) - twice (rem d ((d-t)*j+a))

#print axioms collision

theorem plus_minus (tt : t<d) (et : t*3 ≡ 1 [MOD d]) :
    (t+1)*3 ≡ 4 [MOD d] ∧ (d-t+1)*3 ≡ 2 [MOD d] := by
  constructor
  · rw [Nat.succ_mul]
    exact et.add_right 3
  · apply Nat.ModEq.add_left_cancel et
    rw [← add_mul,← add_assoc,Nat.add_sub_of_le tt.le,Nat.succ_mul]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d 3)).add_right 3

theorem bounds (hd : 4<d) (tt : t<d) (et : t*3 ≡ 1 [MOD d]) :
    1<t ∧ t+1<d := by
  have lo : 1<t := by
    by_contra! h
    have := et.eq_of_lt_of_lt (by omega) (by omega)
    omega
  have hi : t+1 ≠ d := by
    intro h
    have e := (plus_minus tt et).1
    rw [h] at e
    have f : 4 ≡ 0 [MOD d] :=
      e.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d 3))
    have := f.eq_of_lt_of_lt (by omega) (by omega)
    omega
  exact ⟨lo,by omega⟩

theorem units (hd : 4<d) (od : Odd d) (tt : t<d) (et : t*3 ≡ 1 [MOD d]) :
    (t+1).Coprime d ∧ (d-t+1).Coprime d := by
  obtain ⟨e,f⟩ := plus_minus tt et
  have c := Nat.coprime_two_left.mpr od
  exact ⟨Nat.Coprime.of_dvd_left (dvd_mul_right _ _) (coEq (by omega)
    (show Nat.Coprime 4 d from c.mul_left c) e),
    Nat.Coprime.of_dvd_left (dvd_mul_right _ _) (coEq (by omega) c f)⟩

theorem inv_eq {u z : ℕ} (hv : 4<v) (cu : u.Coprime v)
    (e : u*3 ≡ z [MOD v]) :
    z*inv v u ≡ 3 [MOD v] := by
  apply (e.symm.mul_right (inv v u)).trans
  rw [mul_comm u 3,mul_assoc]
  simpa using (idInv (by omega) cu).mul_left 3

theorem ratio {w : ℕ} (hv : 4<v) (e : w ≡ 3 [MOD v]) :
    ∃ n, w=3+v*n := by
  have f : w%v=3 := by
    unfold Nat.ModEq at e
    rwa [Nat.mod_eq_of_lt (by omega : 3<v)] at e
  exact ⟨w/v,by rw [← f]; exact (Nat.mod_add_div w v).symm⟩

theorem inv_values (hv : 4<v) (ov : Odd v) (u w : ℕ) (cu : u.Coprime v) (cw : w.Coprime v)
    (e : u*3 ≡ 4 [MOD v]) (f : w*3 ≡ 2 [MOD v]) :
    (4*inv v u=3+v ∨ 4*inv v u=3+3*v) ∧ 2*inv v w=3+v := by
  have lu := (inv_spec (by omega) cu).1
  have lw := (inv_spec (by omega) cw).1
  have o := Nat.odd_iff.mp ov
  constructor
  · obtain ⟨n,hn⟩ := ratio hv (inv_eq hv cu e)
    rcases n with _|_|_|_|n
    · simp at hn;omega
    · simp at hn;omega
    · rw [Nat.mul_succ,mul_one] at hn;omega
    · rw [Nat.mul_succ,Nat.mul_succ,mul_one] at hn;omega
    · rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ] at hn;omega
  · obtain ⟨n,hn⟩ := ratio hv (inv_eq hv cw f)
    rcases n with _|_|n
    · simp at hn;omega
    · simpa using hn
    · rw [Nat.mul_succ,Nat.mul_succ] at hn;omega

def chi (v : ℕ) : Bit := if v%4=1 then 1 else 0

theorem sign_value {x y : ℕ} (hv : 4<v)
    (hx : 4*x=3+v ∨ 4*x=3+3*v) (hy : 2*y=3+v) :
    (high v (x+v-1) : Bit) + high v (y+v-1) = chi v ∧
    (high v (v+1-x) : Bit) + high v (v+1-y) = chi v := by
  unfold high chi
  rw [show x+v-1=x-1+v by omega,show y+v-1=y-1+v by omega,
      Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : x-1<v),
      Nat.mod_eq_of_lt (by omega : y-1<v),Nat.mod_eq_of_lt (by omega : v+1-x<v),
      Nat.mod_eq_of_lt (by omega : v+1-y<v)]
  constructor <;> split_ifs <;> first | omega | decide

variable {l : ℕ}

theorem chi_sum (op : Odd p) (os : Odd s) : chi p + chi s + chi (p*s) = 1 := by
  have o := Nat.odd_iff.mp op
  have q := Nat.odd_iff.mp os
  have hp : p%4=1 ∨ p%4=3 := by omega
  have hs : s%4=1 ∨ s%4=3 := by omega
  unfold chi
  rw [Nat.mul_mod p s 4]
  rcases hp with h|h <;> rcases hs with g|g <;> rw [h,g] <;> decide

theorem piece_delta (hd : 4<d) (od : Odd d) (tt : t<d) (et : t*3 ≡ 1 [MOD d])
    (hv : 4<v) (ov : Odd v) (dv : v ∣ d) (hl : l=0 ∨ l=d) :
    (piece d l d (t+1) v : Bit) + piece d l d (d-t+1) v = chi v := by
  obtain ⟨e,f⟩ := plus_minus tt et
  obtain ⟨cu,cw⟩ := units hd od tt et
  obtain ⟨hx,hy⟩ := inv_values hv ov _ _ (Nat.Coprime.of_dvd_right dv cu)
    (Nat.Coprime.of_dvd_right dv cw) (e.of_dvd dv) (f.of_dvd dv)
  obtain ⟨pos,neg⟩ := sign_value hv hx hy
  rcases hl with rfl|rfl
  · simpa [piece] using neg
  · simpa [piece,show 0<l by omega,show l≠0 by omega] using pos

theorem target_delta (hp : 4<p) (hs : 4<s) (op : Odd p) (os : Odd s)
    (tt : t<p*s) (et : t*3 ≡ 1 [MOD p*s]) (hl : l=0 ∨ l=p*s) :
    (target p s l (p*s,t+1):Bit) + target p s l (p*s,p*s-t+1) = 1 := by
  have hd := hp.trans_le (Nat.le_mul_of_pos_right p (by omega : 0<s))
  have f := piece_delta hd (op.mul os) tt et hp op (dvd_mul_right p s) hl
  have g := piece_delta hd (op.mul os) tt et hs os (dvd_mul_left s p) hl
  have h := piece_delta hd (op.mul os) tt et hd (op.mul os) (dvd_refl _) hl
  simp only [target,beq_self_eq_true,↓reduceIte,Nat.cast_add]
  linear_combination f+g+h+chi_sum op os

theorem no_exception (hp : 4<p) (hs : 4<s) (op : Odd p) (os : Odd s)
    (ct : Nat.Coprime 3 (p*s)) (ha : quarter a (p*s))
    (hl : l=0 ∨ l=p*s) (X : ℕ → Bit) :
    ¬ Fits p s a l X := by
  intro fit
  have hd := hp.trans_le (Nat.le_mul_of_pos_right p (by omega : 0<s))
  let t := inv (p*s) 3
  obtain ⟨tt,et⟩ : t<p*s ∧ t*3 ≡ 1 [MOD p*s] := inv_spec (by omega) ct
  obtain ⟨tl,tr⟩ := bounds hd tt et
  obtain ⟨cu,cw⟩ := units hd (op.mul os) tt et
  have f := fit (p*s,t+1) (test_mem.mpr ⟨.inr (.inr rfl),tr,by omega,cu⟩)
  have g := fit (p*s,p*s-t+1) (test_mem.mpr ⟨.inr (.inr rfl),by omega,by omega,cw⟩)
  have h := target_delta hp hs op os tt et hl
  rw [← f,← g] at h
  simp only [collision (op.mul os) ha tt et,twice] at h
  exact zero_ne_one h

#print axioms no_exception
end FirstPrimes.PairSpan.Collision
