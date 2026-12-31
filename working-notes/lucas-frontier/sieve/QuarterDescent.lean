import FirstPrimes.QuarterTwoThree

/-!
Descent in §5 of common-quarter.md. The odd cofactor may have arbitrary
prime powers, provided it introduces no new primes. The proof works directly
with the upper-quarter floor sums used by QuarterTwo.no_period_all.
Ian Doxsee used Astra 6.3 extensively in this research.
-/
namespace FirstPrimes.QuarterDescent

open Finset FirstPrimes.QuarterLaw FirstPrimes.QuarterTransport
open FirstPrimes.LatticeBridge (places)
open FirstPrimes.DropThree (term)

variable {k s : ℕ} {u x t : ℤ}

/-- The bit at one position, extended by zero at nonunits. -/
def bit (k : ℕ) (x u : ℤ) (j : ℕ) : ZMod 2 :=
  if k.Coprime j then term k (u*x) j + term k x j else 0

theorem bit_add (hk : 1 < k) (ou : Odd u) (x : ℤ) (j : ℕ) :
    bit k x u (k+j) = bit k x u j := by
  simp only [bit,add_comm k j,Nat.coprime_add_self_right]
  split
  · have shift (w : ℤ) : term k w (j+k) = term k w j + (w : ZMod 2) := by
      unfold term
      rw [Nat.cast_add,mul_add,mul_comm w (k:ℤ),Int.add_mul_ediv_left _ _ (by omega : (k:ℤ) ≠ 0)]
      push_cast
      rfl
    obtain ⟨a,ha⟩ := ou
    rw [shift,shift,ha]
    push_cast
    rw [show (2:ZMod 2) = 0 by decide]
    have hh : (x:ZMod 2) + x = 0 := CharTwo.add_self_eq_zero _
    linear_combination hh
  · rfl

theorem bit_refl (hk : 1 < k) (ou : Odd u) (cu : u.natAbs.Coprime k)
    (nx : ¬ (k:ℤ) ∣ x) {j : ℕ} (hj : j ≤ k) :
    bit k x u (k-j) = bit k x u j := by
  have c : k.Coprime (k-j) ↔ k.Coprime j := by
    exact Nat.coprime_self_sub_right hj
  simp only [bit,c]
  split
  next h =>
    have refl (w : ℤ) (nw : ¬(k:ℤ) ∣ w) :
        term k w (k-j) = -(term k w j) - 1 + (w:ZMod 2) := by
      have nd : ¬ (k:ℤ) ∣ w*j := fun d => nw (h.isCoprime.dvd_of_dvd_mul_right d)
      unfold term
      rw [Nat.cast_sub hj,show w*((k:ℤ)-j) = -(w*j) + k*w by ring,
        Int.add_mul_ediv_left _ _ (by omega : (k:ℤ) ≠ 0),Int.neg_ediv,if_neg nd,
        Int.sign_eq_one_of_pos (by omega)]
      push_cast
      rfl
    rw [refl (u*x) (by rw [mul_comm]; exact SineUnit.nondiv nx cu),refl x nx]
    obtain ⟨a,ha⟩ := ou
    rw [ha]
    push_cast
    rw [show (2:ZMod 2) = 0 by decide]
    generalize term k ((2*a+1)*x) j = p
    generalize term k x j = q
    exact (by decide +kernel : ∀ p q z a : ZMod 2,
      -p-1+(0*a+1)*z + (-q-1+z) = p+q) p q x a
  · rfl

def pref (f : ℕ → ZMod 2) (n : ℕ) := ∑ i ∈ range n, f i

theorem pref_symm (ok : Odd k) (f : ℕ → ZMod 2)
    (symm : ∀ j ≤ k, f (k-j) = f j) (t : ℕ) (ht : t ≤ k+1) :
    pref f (k+1-t) = pref f t := by
  have zero : pref f (k+1) = 0 := by
    apply sum_involution (fun i _ => k-i)
    · intro i hi
      rw [symm i (by have := mem_range.mp hi; omega),CharTwo.add_self_eq_zero]
    · intro i hi _ h
      obtain ⟨a,ha⟩ := ok
      have := mem_range.mp hi
      omega
    · intro i _
      exact mem_range.mpr (by omega)
    · intro i hi
      have := mem_range.mp hi
      omega
  have split : pref f (k+1) = pref f (k+1-t) + pref f t := by
    unfold pref
    conv_lhs => rw [← Nat.sub_add_cancel ht]
    rw [sum_range_add]
    congr 1
    rw [← sum_range_reflect f t]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show k+1-t+i = k-(t-1-i) by omega,symm _ (by omega)]
  rw [split] at zero
  exact (by decide : ∀ a b : ZMod 2, a+b=0 → a=b) _ _ zero

theorem pref_add (hk : 1 < k) (ok : Odd k) (ou : Odd u) (cu : u.natAbs.Coprime k)
    (nx : ¬ (k:ℤ) ∣ x) (t : ℕ) :
    pref (bit k x u) (k+t) = pref (bit k x u) t := by
  have z := pref_symm ok (bit k x u) (fun _ h => bit_refl hk ou cu nx h) 1 (by omega)
  simp only [Nat.add_sub_cancel,pref,Finset.sum_range_one,show bit k x u 0 = 0 by simp [bit];omega] at z
  unfold pref
  rw [sum_range_add,z,zero_add]
  exact sum_congr rfl (fun i _ => bit_add hk ou x i)

/-- The support hypothesis is equivalent to saying the odd stride introduces
no new primes. -/
def Supported (s k : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ s → p ∣ k

theorem cop (h : Supported s k) (j : ℕ) :
    (s*k).Coprime j ↔ k.Coprime j := by
  rw [Nat.coprime_mul_iff_left]
  refine ⟨And.right,fun a => ⟨?_,a⟩⟩
  by_contra bad
  obtain ⟨p,hp,ps,pj⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  exact hp.coprime_iff_not_dvd.mp (a.of_dvd_left (h p hp ps)) pj

theorem as_pref (h : Supported s k) (hs : 0<s) (odd : Odd (s*k)) (x u : ℤ) :
    upper (s*k) (u*(s*x)) + upper (s*k) (s*x) =
      pref (bit k x u) (s*k/2+1) - pref (bit k x u) (s*k/4+1) := by
  have cut (w : ℤ) (i : ℕ) : term (s*k) (s*w) i = term k w i := by
    unfold term
    rw [Nat.cast_mul,mul_assoc,Int.mul_ediv_mul_of_pos _ _ (by omega : 0 < (s:ℤ))]
  rw [mul_left_comm u (s:ℤ), upper, upper, ← sum_add_distrib]
  unfold pref
  rw [← sum_Ico_eq_sub _ (by omega : s*k/4+1 ≤ s*k/2+1)]
  simp only [cut,← mul_add]
  simp only [ite_mul,one_mul,zero_mul,bit,← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [mem_filter,places,mem_range,mem_Ico,cop h]
  have := Nat.odd_iff.mp odd
  omega

/-- Each complete period cancels. For a stride 3 modulo 4 the remaining
interval is reflected, and the bit is invariant under that reflection. -/
theorem trim (hk : 1 < k) (ok : Odd k) (os : Odd s) (ou : Odd u)
    (cu : u.natAbs.Coprime k) (nx : ¬ (k:ℤ) ∣ x) :
    pref (bit k x u) (s*k/2+1) - pref (bit k x u) (s*k/4+1) =
      pref (bit k x u) (k/2+1) - pref (bit k x u) (k/4+1) := by
  have per (a j : ℕ) : pref (bit k x u) (a*k+j) = pref (bit k x u) j := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_mul,add_comm (a*k),add_assoc,pref_add hk ok ou cu nx,ih]
  have reflected := pref_symm ok (bit k x u) (fun _ h => bit_refl hk ou cu nx h)
    (k/4+1) (by omega)
  have par := Nat.odd_iff.mp ok
  obtain ⟨a,rfl⟩ := os
  rw [show (2*a+1)*k/2+1 = a*k+(k/2+1) by rw [add_mul,one_mul,mul_assoc];omega,per]
  rcases Nat.even_or_odd a with ⟨b,hb⟩|⟨b,hb⟩
  · rw [show (2*a+1)*k/4+1 = b*k+(k/4+1) by
          rw [hb,add_mul,one_mul,mul_assoc,add_mul];omega,per]
  · rw [show (2*a+1)*k/4+1 = b*k+(k+1-(k/4+1)) by
          rw [hb,add_mul,one_mul,mul_assoc,add_mul,one_mul,mul_assoc];omega,per,reflected]

theorem change (hk : 1 < k) (ok : Odd k) (os : Odd s) (hs : Supported s k)
    (ou : Odd u) (cu : u.natAbs.Coprime k) (nx : ¬ (k:ℤ) ∣ x) :
    upper (s*k) (u*(s*x)) + upper (s*k) (s*x) = upper k (u*x) + upper k x := by
  have pos : 0 < s := by have := Nat.odd_iff.mp os; omega
  have h1 : Supported 1 k := fun _ hp d => False.elim (hp.not_dvd_one d)
  rw [as_pref hs pos (os.mul ok), trim hk ok os ou cu nx]
  simpa only [one_mul,Nat.cast_one] using (as_pref h1 (by decide) (by simpa using ok) x u).symm

/-- Arbitrary powers of the primes already present do not create a period. -/
theorem period_down (hk : 1 < k) (ok : Odd k) (os : Odd s) (hs : Supported s k)
    (ct : t.natAbs.Coprime k) (h : Period (s*k) t) : Period k t := by
  intro x u ox nx ou cu
  have pos : 0 < (s:ℤ) := by have := Nat.odd_iff.mp os; omega
  have nd : ¬ ((s*k:ℕ):ℤ) ∣ (s:ℤ)*x := by
    rw [Nat.cast_mul]
    exact fun e => nx ((mul_dvd_mul_iff_left pos.ne').mp e)
  have big : u.natAbs.Coprime (s*k) := ((cop hs _).mpr cu.symm).symm
  have h0 := h (s*x) u (Odd.mul (by exact_mod_cast os : Odd (s:ℤ)) ox) nd ou big
  rw [change hk ok os hs ou cu nx, mul_left_comm t (s:ℤ),
      change hk ok os hs ou cu (by rw [mul_comm];exact SineUnit.nondiv nx ct)] at h0
  exact h0

/-- With two or more distinct odd prime factors, repetitions never defeat
the doubling obstruction. No squarefreeness assumption on the index. -/
theorem no_double {m : ℕ} (om : Odd m) (size : 2 ≤ m.primeFactors.card)
    (ot : Odd t) (pt : t ≡ 2 [ZMOD (m:ℤ)]) : ¬ Period m t := by
  let d := ∏ p ∈ m.primeFactors, p
  have pp (p) (h : p ∈ m.primeFactors) := (Nat.mem_primeFactors.mp h).1
  have fac : d.primeFactors = m.primeFactors := Nat.primeFactors_prod pp
  have sf : Squarefree d := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun p h => (pp p h).squarefree)
    intro a ha b hb ne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pp a ha) (pp b hb)).mpr ne)
  have hd : 1 < d := by
    by_contra! le
    have z : d = 1 := by have := sf.ne_zero; omega
    rw [← fac,z] at size
    simp at size
  have dv : d ∣ m := Nat.prod_primeFactors_dvd m
  obtain ⟨s,hs⟩ := dv
  rw [mul_comm] at hs
  have ok := Nat.odd_mul.mp (hs ▸ om : Odd (s*d))
  have supp : Supported s d := by
    intro p hp ps
    have pm : p ∣ m := by rw [hs]; exact dvd_mul_of_dvd_left ps d
    have mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,pm,by have := Nat.odd_iff.mp om;omega⟩
    exact (Nat.mem_primeFactors.mp (fac.symm ▸ mem : p ∈ d.primeFactors)).2.1
  have pt' : t ≡ 2 [ZMOD (d:ℤ)] := pt.of_dvd (by exact_mod_cast (show d ∣ m by rw [hs];exact dvd_mul_left _ _))
  have ct : t.natAbs.Coprime d :=
    (ResidueMoves.gcd_eq pt').trans (Nat.coprime_two_left.mpr ok.2).gcd_eq_one
  intro bad
  have per := period_down hd ok.2 ok.1 supp ct (show Period (s*d) t by rw [← hs];exact bad)
  apply QuarterTwo.no_period_all (by omega) ok.2 sf (by rw [fac]; exact size)
    ot ct 1 (Or.inl (by rw [pow_one];exact pt')) per

/-- Changing the argument by one modulus keeps the floor change unchanged
even though single floors can change parity. -/
theorem shift_arg (hk : 0 < k) (ou : Odd u) (x a : ℤ) :
    upper k (u*(x+k*a)) + upper k (x+k*a) = upper k (u*x) + upper k x := by
  unfold upper
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have cut (w b : ℤ) : term k (w+k*b) j = term k w j + ↑(b*j) := by
    unfold term
    rw [add_mul,mul_assoc (k:ℤ),Int.add_mul_ediv_left _ _ (by omega : (k:ℤ) ≠ 0)]
    push_cast
    rfl
  rw [← mul_add,← mul_add,mul_add u,mul_left_comm u (k:ℤ),cut,cut]
  congr 1
  have cast : (u:ZMod 2) = 1 := by
    obtain ⟨v,hv⟩ := ou
    rw [hv];push_cast
    simp only [show (2:ZMod 2)=0 by decide,zero_mul,zero_add]
  push_cast
  rw [cast,one_mul,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]

/-- The retained level 9 uses x=1, u=7. -/
theorem nine : ¬ Period 9 2 := by
  intro bad
  have h := bad 1 7 (by decide) (by decide) (by decide) (by decide)
  exact (by decide +kernel : upper 9 (7*(2*1)) + upper 9 (2*1) ≠ upper 9 (7*1) + upper 9 1) h

theorem three_power (a : ℕ) : ¬ Period (3^a * 9) 2 := by
  have h : Supported (3^a) 9 := by
    intro p hp dv
    exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow dv) 3
  exact fun per => nine (period_down (by decide) (by decide) (Odd.pow (by decide : Odd (3:ℕ)))
    h (by decide) per)

/-- A literal factor of two, as used by the arithmetic comparison, works
without first choosing an odd representative modulo the index. -/
theorem doubling {m : ℕ} (om : Odd m)
    (size : 2 ≤ m.primeFactors.card ∨ ∃ a : ℕ, m = 3^a * 9) : ¬ Period m 2 := by
  rcases size with h|⟨a,rfl⟩
  · have pos : 0 < m := by have := Nat.odd_iff.mp om; omega
    intro per
    apply no_double om h (t:=(2:ℤ)+m)
      (Int.odd_iff.mpr (by have := Nat.odd_iff.mp om;omega))
      (Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩)
    intro x u ox nx ou cu
    rw [add_mul,shift_arg pos ou]
    exact per x u ox nx ou cu
  · exact three_power a

theorem upper_period {m : ℕ} (hm : 0 < m) {y : ℤ} (e : x ≡ y [ZMOD 2*(m:ℤ)]) :
    upper m x = upper m y := by
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp e
  unfold upper
  refine sum_congr rfl fun j _ => ?_
  have eq : y*j = x*j + m*(2*a*j) := by rw [show y=x+2*m*a by linarith];ring
  unfold term
  rw [eq, Int.add_mul_ediv_left _ _ (by omega : (m:ℤ) ≠ 0)]
  push_cast
  simp [show (2:ZMod 2) = 0 by decide]

/-- A nonzero test in exactly the form obtained after taking norms.
The two bits are those at the argument and its double. -/
theorem sign_test {m : ℕ} (om : Odd m)
    (size : 2 ≤ m.primeFactors.card ∨ ∃ a : ℕ, m = 3^a * 9) :
    ∃ x u : ℤ, Odd x ∧ ¬(m:ℤ) ∣ x ∧ 0 < u ∧ Odd u ∧ u.natAbs.Coprime m ∧
      (∑ j ∈ places m, (if m < 4*j then 1 else 0 : ZMod 2) *
        (LatticeBridge.unitBit m (2*x) u j + LatticeBridge.unitBit m x u j)) = 1 := by
  have bad := doubling om size
  unfold Period at bad
  push Not at bad
  obtain ⟨x,u,ox,nx,ou,cu,ne⟩ := bad
  have pos : 0 < m := by have := Nat.odd_iff.mp om;omega
  let v := u % (2*(m:ℤ))
  have ve : v ≡ u [ZMOD 2*(m:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨u / (2*(m:ℤ)), by unfold v; linarith [Int.emod_add_mul_ediv u (2*(m:ℤ))]⟩
  have ov : Odd v := by
    have hh := ve.of_dvd (dvd_mul_right (2:ℤ) m)
    rw [Int.odd_iff]
    exact (show v%2 = u%2 from hh).trans (Int.odd_iff.mp ou)
  have vp : 0 < v := by
    have h : 0 ≤ v := Int.emod_nonneg _ (by omega)
    have := Int.odd_iff.mp ov
    omega
  have vc : v.natAbs.Coprime m :=
    (ResidueMoves.gcd_eq (ve.of_dvd (dvd_mul_left (m:ℤ) 2))).trans cu
  refine ⟨x,v,ox,nx,vp,ov,vc,?_⟩
  have e : (∑ j ∈ places m, (if m < 4*j then 1 else 0 : ZMod 2) *
        (LatticeBridge.unitBit m (2*x) v j + LatticeBridge.unitBit m x v j)) =
      (upper m (v*(2*x)) + upper m (2*x)) + (upper m (v*x) + upper m x) := by
    simp only [LatticeBridge.unitBit,upper,mul_add,sum_add_distrib,mul_comm v]
  rw [e,upper_period pos (ve.mul_right (2*x)),upper_period pos (ve.mul_right x)]
  exact (by decide : ∀ a b : ZMod 2, a ≠ b → a+b=1) _ _ ne

/-- Conditional on the arithmetic orthogonality assertion. In particular
this does not assume squarefreeness or a no-period theorem on m. -/
theorem witness (P Q : ℤ) (a m : ℕ) (om : Odd m)
    (size : 2 ≤ m.primeFactors.card ∨ ∃ e : ℕ, m = 3^e * 9)
    (orthogonal : (¬∃ l, Lucas.OddAt P (-Q) l (2^a*m)) →
      ∀ x u : ℤ, Odd x → ¬(m:ℤ) ∣ x → 0 < u → Odd u → u.natAbs.Coprime m →
        (∑ j ∈ places m, (if m < 4*j then 1 else 0 : ZMod 2) *
          (LatticeBridge.unitBit m (2*x) u j + LatticeBridge.unitBit m x u j)) = 0) :
    ∃ l, Lucas.OddAt P (-Q) l (2^a*m) := by
  by_contra bad
  obtain ⟨x,u,ox,nx,pu,ou,cu,e⟩ := sign_test om size
  exact one_ne_zero (e.symm.trans (orthogonal bad x u ox nx pu ou cu))

#print axioms change
#print axioms period_down
#print axioms no_double
#print axioms nine
#print axioms doubling
#print axioms sign_test
#print axioms witness
end FirstPrimes.QuarterDescent
