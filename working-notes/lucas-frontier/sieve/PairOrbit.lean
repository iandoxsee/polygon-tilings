import PairStair
import PairReflect

/-! Removing the ordinary inverse parameters from the comparison of one
upper fiber and the two corresponding lower rows. -/
namespace FirstPrimes.PairSpan
open Finset
variable {p s j x y a u : ℕ}

def H (d z : ℕ) : Bit := high d z
def sig (p s z : ℕ) : Bit := H (p*s) z + H p z + H s z

theorem rem_mult (op : Odd p) (s y : ℕ) :
    rem (p*s) (p*y) = rem s y := by
  have ep : (p:Bit) = 1 := by rw [← ZMod.natCast_mod _ 2,Nat.odd_iff.mp op,Nat.cast_one]
  rw [rem,rem,Nat.mul_mod_mul_left,Nat.cast_mul,ep,one_mul]

theorem h_mult (op : Odd p) (os : Odd s) (y : ℕ) : H (p*s) (p*y) = H s y := by
  rw [H,H,high_rem (op.mul os),high_rem os,mul_left_comm 2 p,rem_mult op]

theorem fiber_H (os : Odd s) (op : Odd p) (co : j.Coprime p) (z : ℕ) :
    (∑ i ∈ range p, H (s*p) (z+s*(i*j))) =
      H s z + ∑ i ∈ range p, (i:Bit) := by
  have es : (s:Bit) = 1 := by rw [← ZMod.natCast_mod _ 2,Nat.odd_iff.mp os,Nat.cast_one]
  have sp : 0<s := by obtain ⟨k,h⟩ := os;omega
  have e (i : ℕ) : H (s*p) (z+s*(i*j)) = rem (s*p) (2*z+s*(i*(2*j))) := by
    rw [H,high_rem (os.mul op)]
    congr 1;ring
  simp only [e]
  rw [fiber_rem sp op ((Nat.coprime_two_left.mpr op).mul_left co),H,high_rem os]
  simp only [Nat.cast_mul,es,one_mul]

theorem full_sig (op : Odd p) (os : Odd s) (co : s.Coprime p) (z : ℕ) :
    (∑ i ∈ range p, sig p s (z+s*i)) = 0 := by
  have top := fiber_H os op (j:=1) (by simp) z
  simp only [mul_one,mul_comm s p] at top
  have lower := fiber_H (s:=1) (by decide) op co z
  simp only [one_mul,mul_comm _ s] at lower
  have bottom (i : ℕ) : H s (z+s*i) = H s z := by simp [H,high]
  have one : H 1 z=0 := by simp [H,high,Nat.mod_one]
  simp only [sig,sum_add_distrib,bottom,odd_sum op]
  rw [top,lower,one,zero_add,add_assoc (H s z),twice,add_zero,twice]

theorem ordinary_target (op : Odd p) (os : Odd s) (co : s.Coprime p) (y : ℕ) (c k : Bit) :
    (∑ i ∈ (range p).erase 0, (sig p s (p*y+s*i)+c)) =
      (H s (p*y)+k)+(H s y+k) := by
  have pos : 0<p := by obtain ⟨w,h⟩ := op;omega
  have eq := sum_erase_add (range p) (fun i => sig p s (p*y+s*i)+c)
    (mem_range.mpr pos)
  simp only [mul_zero,add_zero] at eq
  rw [sum_add_distrib (s:=range p),full_sig op os co,odd_sum op,zero_add] at eq
  have z : H p (p*y) = 0 := by simp [H,high]
  rw [sig,h_mult op os,z,add_zero] at eq
  linear_combination eq - twice (H s y) - twice (H s (p*y)) - twice k

#print axioms ordinary_target

def shiftError (p s a j x : ℕ) :=
  rem (p*s) ((p*x-1)*j+a) + rem s ((x-1)*j+a)

theorem fiber_coeff (op : Odd p) (os : Odd s) (cj : j.Coprime p) (px : 0<x) (a : ℕ) :
    (∑ i ∈ (range p).erase 0, (entry a j (p*s,p*x+s*i):Bit)) =
    (entry a j (s,p*x):Bit)+(entry a j (s,x):Bit)+shiftError p s a j x := by
  have pos : 0<p := by obtain ⟨w,h⟩ := op;omega
  have h := Nat.mul_pos pos px
  have eq := sum_erase_add (range p) (fun i => (entry a j (p*s,p*x+s*i):Bit))
    (mem_range.mpr pos)
  simp only [mul_zero,add_zero] at eq
  have row := fiber_row os op cj h a
  rw [mul_comm s p] at row
  rw [row,entry_rem (op.mul os) h,mul_assoc p x j,rem_mult op] at eq
  rw [entry_rem os px,shiftError]
  linear_combination eq
    - twice (rem (p*s) ((p*x-1)*j+a)) - twice (rem s (x*j)) -
    twice (rem s ((x-1)*j+a))

/-- Under upper equality the lower error propagates on multiplication orbits. -/
theorem propagate {D : Type} (f : D → D) (err : D → Bit)
    (local_eq : ∀ u, err (f u)+err u=0)
    (base : D → Prop) (meets : ∀ y, ∃ u, base u ∧ ∃ n : ℕ, f^[n] u=y)
    (zero : ∀ u, base u → err u=0) : ∀ y, err y=0 := by
  intro y
  obtain ⟨u,hu,n,rfl⟩ := meets y
  induction n with
  | zero => exact zero u hu
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := local_eq (f^[n] u)
    rw [ih,add_zero] at h
    exact h

#print axioms fiber_coeff
#print axioms propagate

/-- The exceptional orientations differ from the ordinary reference
only by constants and indicators of the two special unit residues. -/
theorem exceptional_delta (op : Odd p) (hp : 2<p) (cu : u.Coprime p) :
    let w := inv p u
    let one : Bit := if u%p=1 then 1 else 0
    let two : Bit := if u%p=2 then 1 else 0
    H p (w+p-1)=H p w+two ∧ H p (p+1-w)=H p w+two+one+1 := by
  intro w one two
  have hp' : 1<p := by omega
  have odd := Nat.odd_iff.mp op
  obtain ⟨wl,we⟩ : w<p ∧ w*u ≡ 1 [MOD p] := inv_spec hp' cu
  have wp : 0<w := by
    have cw := Nat.coprime_of_mul_modEq_one u we
    have nz := nonzero_res hp' cw
    rw [Nat.mod_eq_of_lt wl] at nz
    omega
  have special (k : ℕ) (hk : k<p) : u%p=k ↔ k*w ≡ 1 [MOD p] := by
    have h : u*w ≡ 1 [MOD p] := by rw [mul_comm];exact we
    constructor
    · intro e
      have ek : k ≡ u [MOD p] := by unfold Nat.ModEq;rw [Nat.mod_eq_of_lt hk,e]
      exact (ek.mul_right w).trans h
    · intro e
      have cw := Nat.coprime_of_mul_modEq_one u we
      have c := Nat.ModEq.cancel_right_of_coprime cw.symm (h.trans e.symm)
      unfold Nat.ModEq at c
      rwa [Nat.mod_eq_of_lt hk] at c
  have e1 : u%p=1 ↔ w=1 := by
    rw [special 1 hp',one_mul]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt wl,Nat.mod_eq_of_lt hp']
  have e2 : u%p=2 ↔ 2*w=p+1 := by
    rw [special 2 hp]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hp']
    by_cases e : 2*w<p
    · rw [Nat.mod_eq_of_lt e];omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  have a : (w+p-1)%p=w-1 := by
    rw [show w+p-1=w-1+p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have b : (p+1-w)%p=if w=1 then 0 else p+1-w := by
    split
    · rename_i e;rw [e,Nat.add_sub_cancel,Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have two0 : (1:Bit)+1=0 := twice 1
  simp only [one,two,H,high,e1,e2,a,b,Nat.mod_eq_of_lt wl]
  split_ifs <;> first | omega | decide

#print axioms exceptional_delta

def evalRow (J : Finset ℕ) (X : ℕ → Bit) (a m u : ℕ) :=
  ∑ j ∈ J, (entry a j (m,u):Bit)*X j

/-- Sum the upper equations on one fiber. The two sides may enumerate
the fiber in different orders. A nonzero correction accounts for a shifted
reference, with zero correction in the ordinary case. -/
theorem local_transport (op : Odd p) (os : Odd s) (co : s.Coprime p)
    (J : Finset ℕ) (cj : ∀ j ∈ J, j.Coprime p) (X : ℕ → Bit) (px : 0<x)
    (a y : ℕ) (c k correction : Bit)
    (upper : (∑ i ∈ (range p).erase 0, evalRow J X a (p*s) (p*x+s*i)) =
      (∑ i ∈ (range p).erase 0, (sig p s (p*y+s*i)+c)) + correction) :
    (evalRow J X a s (p*x) + (H s y+k)) +
    (evalRow J X a s x + (H s (p*y)+k)) =
    (∑ j ∈ J, shiftError p s a j x * X j) + correction := by
  rw [ordinary_target op os co y c k] at upper
  unfold evalRow at *
  rw [sum_comm] at upper
  have line (j : ℕ) (hj : j ∈ J) :
      (∑ i ∈ (range p).erase 0, (entry a j (p*s,p*x+s*i):Bit)*X j) =
      (entry a j (s,p*x):Bit)*X j + (entry a j (s,x):Bit)*X j +
         shiftError p s a j x * X j := by
    rw [← sum_mul,fiber_coeff op os (cj j hj) px,add_mul,add_mul]
  rw [sum_congr rfl line,sum_add_distrib,sum_add_distrib] at upper
  linear_combination upper + twice (H s (p*y)+k) + twice (H s y+k) -
    twice (∑ j ∈ J, shiftError p s a j x * X j)

#print axioms local_transport
end FirstPrimes.PairSpan
