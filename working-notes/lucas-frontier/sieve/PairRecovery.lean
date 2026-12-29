import PairOrbit
import PairReadout

/-! Recover the smaller-prime target from the raw upper contrast. -/
namespace FirstPrimes.PairSpan
open Finset
variable {p h z w : ℕ}

def weight (p w i : ℕ) : Bit := rem p (i*w) + rem p i

theorem total_weight (op : Odd p) (cw : w.Coprime p) :
    (∑ i ∈ (range p).erase 0, weight p w i) = 0 := by
  have pos : 0<p := by obtain ⟨n,hn⟩ := op; omega
  have A := fiber_rem (r:=1) (by decide) op cw 0
  have B := fiber_rem (r:=1) (j:=1) (by decide) op (by simp) 0
  simp only [one_mul,zero_add,mul_one] at A B
  have eq := sum_erase_add (range p) (weight p w) (mem_range.mpr pos)
  rw [show weight p w 0 = 0 by simp [weight,rem], add_zero] at eq
  rw [eq]
  simp only [weight,sum_add_distrib,A,B,twice]

theorem recover (hp : 1<p) (op : Odd p) (cw : w.Coprime p)
    (ch : h.Coprime p) (hl : h<p) (neg : h+2*z ≡ 0 [MOD p])
    (v : ℕ → Bit) (D : Bit)
    (contrast : ∀ i ∈ (range p).erase 0, v i = D + if i=h then 1 else 0) :
    (∑ i ∈ (range p).erase 0, v i * weight p w i) = H p (z*w) + H p z := by
  have nz := nonzero_res hp ch
  rw [Nat.mod_eq_of_lt hl] at nz
  have mem := mem_erase.mpr ⟨nz,mem_range.mpr hl⟩
  have opposite (i j : ℕ) (c : i.Coprime p) (e : i+j ≡ 0 [MOD p]) :
      rem p i + rem p j = 1 := by
    have M := mirror op (a:=0) (by omega) e
    have bl := Nat.mod_lt i (by omega : 0<p)
    have nn := nonzero_res hp c
    simpa [outside,show 0 < i % p by omega,show 0 < p - i % p by omega] using M
  have e := neg.mul_right w
  rw [add_mul,zero_mul,mul_assoc] at e
  have A := opposite _ _ (ch.mul_left cw) e
  have B := opposite _ _ ch neg
  have decomp (i) (hi : i ∈ (range p).erase 0) :
      v i * weight p w i = D * weight p w i + if i=h then weight p w i else 0 := by
    rw [contrast i hi,add_mul]
    split <;> simp
  rw [sum_congr rfl decomp,sum_add_distrib,← mul_sum,total_weight op cw,
    mul_zero,zero_add,sum_ite_eq',if_pos mem,weight,H,H,high_rem op,high_rem op]
  linear_combination A + B + twice 1 - twice (rem p (2*(z*w))) - twice (rem p (2*z))

#print axioms recover
theorem local_floor (op : Odd p) {s x : ℕ} (os : Odd s)
    (e : 2*z ≡ s*x [MOD p]) :
    H p z = (x : Bit) + ((s*x/p:ℕ):Bit) := by
  have ec (n : ℕ) (o : Odd n) : (n:Bit) = 1 := by
    rw [← ZMod.natCast_mod _ 2,Nat.odd_iff.mp o,Nat.cast_one]
  have div := congrArg (fun i : ℕ => (i:Bit)) (Nat.mod_add_div (s*x) p)
  simp only [Nat.cast_add,Nat.cast_mul,ec p op,ec s os,one_mul] at div
  rw [H,high_rem op,rem,show 2*z%p = s*x%p from e]
  linear_combination div - twice ((s*x/p:ℕ):Bit)

theorem target_table (op : Odd p) {s x y : ℕ} (os : Odd s) (hx : x<p) (hy : y<s)
    (e : 2*z ≡ s*x+p*y [MOD p*s]) :
    sig p s z = ((s*x/p:ℕ):Bit) + ((p*y/s:ℕ):Bit) + stepBit p s x y := by
  have ep : 2*z ≡ s*x [MOD p] := by
    have h := e.of_dvd (dvd_mul_right p s)
    exact h.trans (Nat.add_mul_mod_self_left _ _ _)
  have es : 2*z ≡ p*y [MOD s] := by
    have h := e.of_dvd (dvd_mul_left s p)
    rw [add_comm] at h
    exact h.trans (Nat.add_mul_mod_self_left _ _ _)
  unfold sig
  rw [local_floor op os ep,local_floor os op es,H,crt_bit op os hx hy e]
  linear_combination twice (x:Bit) + twice (y:Bit)

#print axioms target_table
end FirstPrimes.PairSpan
