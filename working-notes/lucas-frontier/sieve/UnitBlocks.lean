import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Totient

/-! A limitation on even periodic probes for a full sieved block. -/
namespace FirstPrimes.UnitBlocks
open Finset

lemma many {M : ℕ} {f : ℤ → ℤ} (period : ∀ x, f (x+M)=f x) (x : ℤ) (t : ℕ) :
    f (x+(M:ℤ)*t)=f x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ,mul_add,mul_one,←add_assoc,period,ih]

lemma affine {M Q : ℕ} (a : ℕ) {f : ℤ → ℤ} (period : ∀ x, f (x+M)=f x)
    (pos : 0<M) (cop : M.Coprime Q) :
    (∑ i∈range M, f (Q*i+a))=∑ i∈range M, f i := by
  let g (i : ℕ) := (Q*i+a)%M
  have h (i : ℕ) : g i ∈ range M := mem_range.mpr (Nat.mod_lt _ pos)
  have inj (i j : ℕ) (hi : i ∈ range M) (hj : j ∈ range M) (e : g i=g j) : i=j := by
    have a : Q*i+a ≡ Q*j+a [MOD M] := e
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
    have z : Q*(i:ℤ)+a=g i+M*(↑((Q*i+a)/M:ℕ):ℤ) := by
      unfold g
      exact_mod_cast (Nat.mod_add_div (Q*i+a) M).symm
    rw [z,many period]


lemma progression {M Q : ℕ} (a r : ℕ) {f : ℤ → ℤ} (period : ∀ x, f (x+M)=f x)
    (pos : 0<M) (cop : M.Coprime Q) :
    (∑ i∈range (M*r), f (Q*i+a))=r*∑ i∈range M, f i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    apply congrArg (fun t => r * (∑ i∈range M,f i)+t)
    rw [←affine a period pos cop]
    apply sum_congr rfl
    intro i _
    have e : (Q:ℤ)*↑(M*r+i:ℕ)+a=Q*i+a+(M:ℤ)*↑(Q*r:ℕ) := by push_cast; ring
    rw [e,many period]

def unitWeight (Q : ℕ) (f : ℤ → ℤ) (i : ℕ) := if Q.Coprime i then f i else 0

lemma grid (Q t : ℕ) (g : ℕ → ℤ) :
    (∑ i∈range (Q*t),g i)=∑ a∈range Q, ∑ j∈range t, g (Q*j+a) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]

lemma weight_add (Q a j : ℕ) (f : ℤ → ℤ) :
    unitWeight Q f (Q*j+a)=if Q.Coprime a then f (Q*j+a) else 0 := by
  have h : Q.Coprime (Q*j+a) ↔ Q.Coprime a := by
    show Q.gcd (Q*j+a)=1 ↔ Q.gcd a=1
    rw [Nat.gcd_rec Q a,Nat.gcd_rec Q (Q*j+a),add_comm (Q*j),Nat.add_mul_mod_self_left]
  simp only [unitWeight,h,Nat.cast_add,Nat.cast_mul]

lemma full {M Q : ℕ} (r : ℕ) {f : ℤ → ℤ} (period : ∀ x, f (x+M)=f x)
    (pos : 0<M) (cop : M.Coprime Q) :
    (∑ i∈range (Q*(M*r)),unitWeight Q f i)=Q.totient*(r*∑ i∈range M, f i) := by
  rw [grid]
  simp_rw [weight_add,sum_ite_irrel,progression _ _ period pos cop,sum_const_zero]
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  rfl

lemma first_half {M Q b r : ℕ} {f : ℤ → ℤ} (period : ∀ x, f (x+M)=f x)
    (symm : ∀ x, f (-x)=f x) (len : 2*b=M*r) (big : 1<Q) :
    (∑ i∈range (Q*(2*b)),unitWeight Q f i)=2*∑ i∈Icc 1 (Q*b), unitWeight Q f i := by
  let g := unitWeight Q f
  have z : g 0=0 := by
    have a : ¬Q.Coprime 0 := fun c => (show Q≠1 by omega) (c.eq_one_of_dvd (dvd_zero Q))
    simp [g,unitWeight,a]
  have e : g (Q*b)=0 := by
    have a : ¬Q.Coprime (Q*b) := fun c => (show Q≠1 by omega) (c.eq_one_of_dvd (dvd_mul_right _ _))
    simp [g,unitWeight,a]
  have rr : (∑ i∈range (Q*b),g i)=∑ i∈Icc 1 (Q*b),g i := by
    have a : range (Q*b+1) = Icc 0 (Q*b) := by ext; simp; omega
    have t : Ioc 0 (Q*b) = Icc 1 (Q*b) := by ext; simp; omega
    have u := sum_range_succ g (Q*b)
    rw [a,Icc_eq_cons_Ioc (Nat.zero_le _),sum_cons,t,z,e,zero_add,add_zero] at u
    exact u.symm
  change (∑ i∈range (Q*(2*b)),g i)=2*∑ i∈Icc 1 (Q*b),g i
  rw [←rr,show Q*(2*b)=Q*b+Q*b by ring,sum_range_add,two_mul]
  apply congrArg (fun t => (∑ i∈range (Q*b), g i)+t)
  rw [←sum_range_reflect (fun i : ℕ => g (Q*b+i)) (Q*b)]
  have u := sum_range_succ' g (Q*b)
  rw [sum_range_succ,z,e,add_zero,add_zero] at u
  conv_rhs => rw [u]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  let k := Q*b+(Q*b-1-i)
  have E : k+(i+1)=Q*(2*b) := by unfold k; rw [show Q*(2*b)=Q*b+Q*b by ring]; omega
  have h : Q.Coprime k ↔ Q.Coprime (i+1) := by
    have l : Q.gcd k ∣ Q.gcd (i+1) := Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.dvd_add_iff_right (Nat.gcd_dvd_right _ _)).mpr
        (E.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (dvd_mul_right Q (2*b))))
    have m : Q.gcd (i+1) ∣ Q.gcd k := Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.dvd_add_iff_left (Nat.gcd_dvd_right _ _)).mpr
        (E.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (dvd_mul_right Q (2*b))))
    unfold Nat.Coprime
    rw [Nat.dvd_antisymm l m]
  have ek : (k:ℤ)= -↑(i+1:ℕ)+M*↑(Q*r:ℕ) := by
    rw [len,mul_left_comm] at E
    have eq : (k:ℤ)+↑(i+1:ℕ)=M*↑(Q*r:ℕ) := by exact_mod_cast E
    omega
  change g k = g (i+1)
  simp only [g,unitWeight,h,ek,many period,symm]

theorem sieve {M Q b r : ℕ} {f : ℤ → ℤ} (period : ∀ x, f (x+M)=f x)
    (symm : ∀ x, f (-x)=f x) (pos : 0<M) (cop : M.Coprime Q)
    (len : 2*b=M*r) (big : 1<Q) :
    2*(∑ i∈Icc 1 (Q*b),unitWeight Q f i)=Q.totient*(r*∑ i∈range M, f i) := by
  rw [←first_half period symm len big,len,full _ period pos cop]

theorem obstruction {M Q b r : ℕ} {f : ℤ → ℤ} (period : ∀ x, f (x+M)=f x)
    (symm : ∀ x, f (-x)=f x) (pos : 0<M) (cop : M.Coprime Q)
    (len : 2*b=M*r) (big : 1<Q) (four : 4∣Q.totient) :
    (∑ i∈Icc 1 (Q*b),unitWeight Q f i)%2=0 := by
  have a := sieve period symm pos cop len big
  obtain ⟨j,hj⟩ := four
  rw [hj,Nat.cast_mul,Nat.cast_ofNat,mul_assoc 4] at a
  omega

theorem two_factors {M Q b r p q : ℕ} {f : ℤ → ℤ} (period : ∀ x, f (x+M)=f x)
    (symm : ∀ x, f (-x)=f x) (pos : 0<M) (cop : M.Coprime Q)
    (len : 2*b=M*r) (big : 1<Q) (hp : 2<p) (hq : 2<q) (pq : p.Coprime q)
    (dp : p∣Q) (dq : q∣Q) :
    (∑ i∈Icc 1 (Q*b),unitWeight Q f i)%2=0 := by
  apply obstruction period symm pos cop len big
  apply dvd_trans _ (Nat.totient_dvd_of_dvd (pq.mul_dvd_of_dvd_of_dvd dp dq))
  rw [Nat.totient_mul pq]
  obtain ⟨u,hu⟩ := Nat.totient_even hp
  obtain ⟨v,hv⟩ := Nat.totient_even hq
  rw [hu,hv]
  exact ⟨u*v,by ring⟩
end FirstPrimes.UnitBlocks
#print axioms FirstPrimes.UnitBlocks.sieve
#print axioms FirstPrimes.UnitBlocks.obstruction
#print axioms FirstPrimes.UnitBlocks.two_factors
