import CosMask
namespace FirstPrimes.CosMask
open Finset

def quotient (D c u w i : ℕ) : ℤ := ((c*(u+i)+w)/D:ℕ)
def residue (D c u w i : ℕ) := (c*(u+i)+w)%D

lemma residue_sum {D c : ℕ} (u w : ℕ) (pos : 0<D) (cop : Nat.Coprime D c) :
    ∑ i∈range D, (residue D c u w i:ℤ)=∑ i∈range D, (i:ℤ) := by
  have h (i : ℕ) : residue D c u w i ∈ range D := mem_range.mpr (Nat.mod_lt _ pos)
  have inj (i j : ℕ) (hi : i ∈ range D) (hj : j ∈ range D)
      (e : residue D c u w i=residue D c u w j) : i=j := by
    have a : c*(u+i)+w ≡ c*(u+j)+w [MOD D] := e
    have b := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel (Nat.ModEq.refl w) a)
    exact (Nat.ModEq.add_left_cancel (Nat.ModEq.refl u) b).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  apply sum_bij (fun i _ => residue D c u w i)
  · exact fun i _ => h i
  · exact fun i hi j hj => inj i j hi hj
  · intro b hb
    obtain ⟨a,ha,e⟩ := surj_on_of_inj_on_of_card_le
      (s:=range D) (t:=range D) (fun i _ => residue D c u w i)
      (fun i _ => h i) inj le_rfl b hb
    exact ⟨a,ha,e.symm⟩
  · intro i _; rfl

lemma arithmetic (D : ℕ) : 2*(∑ i∈range D, (i:ℤ))=(D:ℤ)*(D-1:ℤ) := by
  induction D with
  | zero => simp
  | succ j h =>
    rw [sum_range_succ,mul_add,h]
    push_cast
    ring

lemma floor_sum {D c : ℕ} (u w : ℕ) (pos : 0<D) (cop : Nat.Coprime D c) :
    2*(∑ i∈range D, quotient D c u w i) =
      2*(c:ℤ)*u+(c-1:ℤ)*(D-1:ℤ)+2*w := by
  have a (i : ℕ) : (D:ℤ)*quotient D c u w i + residue D c u w i =
      (c:ℤ)*u + w + (c:ℤ)*i := by
    rw [show (c:ℤ)*u+w+c*i=c*((u:ℤ)+i)+w by ring]
    unfold quotient residue
    exact_mod_cast Nat.div_add_mod (c*(u+i)+w) D
  have h := sum_congr (s₁:=range D) rfl (fun i _ => a i)
  rw [sum_add_distrib,←mul_sum,residue_sum u w pos cop,sum_add_distrib,←mul_sum,sum_const,
    card_range,nsmul_eq_mul] at h
  apply mul_left_cancel₀ (show (D:ℤ)≠0 by omega)
  linear_combination 2*h+((c:ℤ)-1)*arithmetic D

lemma lower_block {v c : ℕ} (hv : 0<v) (hc : c%2=1) (u w : ℕ) :
    (∑ i∈range (2^v), (quotient (2^v) c u w i+quotient (2^v) (3*c) u w i))%2=1 := by
  have a := floor_sum u w (Nat.two_pow_pos v)
    (Nat.Coprime.pow_left v (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hc)))
  have hc' : (3*c)%2=1 := by omega
  have b := floor_sum u w (Nat.two_pow_pos v)
    (Nat.Coprime.pow_left v (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hc')))
  have z : (∑ i∈range (2^v), quotient (2^v) (3*c) u w i) -
      (∑ i∈range (2^v), quotient (2^v) c u w i) =
      2*(c:ℤ)*u+c*((↑(2^v:ℕ):ℤ)-1) := by
    rw [Nat.cast_mul,Nat.cast_ofNat] at b
    apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
    linear_combination b-a
  rw [sum_add_distrib]
  have t : (c*(2^v:ℕ))%2=0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show v≠0 by omega)
    rw [pow_succ,←mul_assoc]
    omega
  have t' : ((c:ℤ)*↑(2^v:ℕ))%2=0 := by exact_mod_cast t
  rw [mul_sub,mul_one,mul_assoc] at z
  omega

theorem lower_pair {v c k : ℕ} (hv : 0<v) (hc : c%2=1) (hk : k%2=1) (u w : ℕ) :
    (∑ i∈range (k*2^v), (quotient (2^v) c u w i+quotient (2^v) (3*c) u w i))%2=1 := by
  let F := fun i => quotient (2^v) c u w i+quotient (2^v) (3*c) u w i
  have H (j : ℕ) : (∑ i∈range (j*2^v), F i)%2=(j:ℤ)%2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul,sum_range_add]
      have a : (∑ x∈range (2^v), F (j*2^v+x))%2=1 := by
        simpa [F,quotient,add_assoc] using lower_block hv hc (u+j*2^v) w
      omega
  change (∑ i∈range (k*2^v), F i)%2=1
  rw [H]
  exact_mod_cast hk
end FirstPrimes.CosMask
