import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-! Reflection converts the two nonzero residue classes modulo three
to a complete affine progression. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.ThreeBlocks
open Finset

def without_three (b : ℕ) (f : ℤ → ℤ) :=
  ∑ i∈Icc 1 (3*b), if 3∣i then 0 else f i

lemma two_sums (b : ℕ) (f : ℤ → ℤ) :
    without_three b f =
    (∑ i∈range b, f (3*i+1))+(∑ i∈range b, f (3*i+2)) := by
  let g := fun i : ℕ => if 3∣i then (0:ℤ) else f i
  have a (k : ℕ) : without_three k f=∑ i∈range (3*k+1),g i := by
    have a : range (3*k+1) = Icc 0 (3*k) := by ext; simp; omega
    have z : Ioc 0 (3*k) = Icc 1 (3*k) := by ext; simp; omega
    rw [a,Icc_eq_cons_Ioc (Nat.zero_le _),sum_cons,z]
    simp [g,without_three]
  rw [a]
  induction b with
  | zero => simp [g]
  | succ j ih =>
    have h : 3*(j+1)+1=3*j+1+1+1+1 := by omega
    rw [h,sum_range_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,sum_range_succ]
    have b1 : g (3*j+1) = f (3*j+1) := by
      unfold g
      rw [if_neg (by omega)]
      push_cast
      rfl
    have b2 : g (3*j+1+1) = f (3*j+2) := by
      unfold g
      rw [if_neg (by omega),show 3*j+1+1=3*j+2 by omega]
      push_cast
      rfl
    have b3 : g (3*j+1+1+1) = 0 := if_pos (by omega)
    rw [b1,b2,b3]
    ring

lemma many {M : ℕ} {f : ℤ → ℤ} (period : ∀ x, f (x+M)=f x) (x : ℤ) (t : ℕ) :
    f (x+(M:ℤ)*t)=f x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ,mul_add,mul_one,←add_assoc,period,ih]

lemma reflect {M b : ℕ} {f : ℤ → ℤ} (period : ∀ x, f (x+M)=f x)
    (symm : ∀ x, f (-x)=f x) (div : M∣2*b) :
    without_three b f = ∑ i∈range (2*b), f (3*i+1) := by
  rw [two_sums,two_mul,sum_range_add]
  apply congrArg (fun t => (∑ i∈range b, f (3*i+1))+t)
  rw [←sum_range_reflect (fun i : ℕ => f (3*i+2)) b]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  obtain ⟨t,ht⟩ := div
  let x : ℤ := 3*(↑(b-1-i:ℕ):ℤ)+2
  have e : 3*(↑(b+i:ℕ):ℤ)+1= -x+M*↑(3*t:ℕ) := by
    have eq : (M:ℤ)*t=2*b := by exact_mod_cast ht.symm
    have sub : (↑(b-1-i:ℕ):ℤ)=(b:ℤ)-1-i := by omega
    unfold x
    rw [sub]
    push_cast
    rw [mul_left_comm (M:ℤ) 3,eq]
    ring
  rw [e,many period,symm]

lemma one_block {M : ℕ} {f : ℤ → ℤ} (period : ∀ x, f (x+M)=f x)
    (pos : 0<M) (cop : M.Coprime 3) :
    (∑ i∈range M, f (3*i+1))=∑ i∈range M, f i := by
  let g (i : ℕ) := (3*i+1)%M
  have h (i : ℕ) : g i ∈ range M := mem_range.mpr (Nat.mod_lt _ pos)
  have inj (i j : ℕ) (hi : i ∈ range M) (hj : j ∈ range M) (e : g i=g j) : i=j := by
    have a : 3*i+1 ≡ 3*j+1 [MOD M] := e
    have b := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) a
    exact (Nat.ModEq.cancel_left_of_coprime cop b).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  apply sum_bij (fun i _ => g i)
  · exact fun i _ => h i
  · exact fun i hi j hj => inj i j hi hj
  · intro b hb
    obtain ⟨a,ha,e⟩ := surj_on_of_inj_on_of_card_le
      (s:=range M) (t:=range M) (fun i _ => g i)
      (fun i _ => h i) inj le_rfl b hb
    exact ⟨a,ha,e.symm⟩
  · intro i _
    have z : 3*(i:ℤ)+1=g i+M*(↑((3*i+1)/M:ℕ):ℤ) := by
      unfold g
      exact_mod_cast (Nat.mod_add_div (3*i+1) M).symm
    rw [z,many period]

theorem exact_sum {M b r : ℕ} {f : ℤ → ℤ} (period : ∀ x, f (x+M)=f x)
    (symm : ∀ x, f (-x)=f x) (pos : 0<M) (cop : M.Coprime 3)
    (len : 2*b=M*r) :
    without_three b f = r * ∑ i∈range M,f i := by
  rw [reflect period symm ⟨r,len⟩,len]
  clear len
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    apply congrArg (fun t => r * (∑ i∈range M,f i)+t)
    rw [←one_block period pos cop]
    apply sum_congr rfl
    intro i _
    have e : 3*(↑(M*r+i:ℕ):ℤ)+1=3*i+1+(M:ℤ)*↑(3*r:ℕ) := by push_cast; ring
    rw [e,many period]

theorem odd_total {v b r : ℕ} {f : ℤ → ℤ} (period : ∀ x, f (x+↑(2^(v+1):ℕ))=f x)
    (symm : ∀ x, f (-x)=f x) (len : b=2^v*r) (odd : r%2=1)
    (weight : (∑ i∈range (2^(v+1)),f i)%2=1) :
    without_three b f%2=1 := by
  have cop := Nat.Coprime.pow_left (v+1) (by decide : Nat.Coprime 2 3)
  have e : 2*b=2^(v+1)*r := by rw [len,pow_succ]; ring
  rw [exact_sum period symm (Nat.two_pow_pos _) cop e,Int.mul_emod,weight,mul_one]
  omega
end FirstPrimes.ThreeBlocks
