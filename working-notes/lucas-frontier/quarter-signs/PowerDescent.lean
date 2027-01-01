import LucasEndpoint

namespace Granville
open LayerPrimitive LucasContact
variable {P Q : ℤ} {t m n : ℕ}

/-- Trace of the t-th powers of the two characteristic roots. -/
def V (P Q : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => P
  | j+2 => P * V P Q (j+1) - Q * V P Q j

private lemma trace_formula {F : Type} [Field F] (a b : F)
    (s : (P:F) = a+b) (p : (Q:F) = a*b) (t : ℕ) :
    (V P Q t:F) = a^t + b^t := by
  match t with
  | 0 => norm_num [V]
  | 1 => simpa [V] using s
  | j+2 =>
    rw [V, Int.cast_sub, Int.cast_mul, Int.cast_mul,
      trace_formula a b s p (j+1), trace_formula a b s p j, s, p]
    simp only [pow_succ]
    ring

theorem powerPair (hp : Admissible P Q) (pt : 0 < t) :
    Admissible (V P Q t) (Q^t) ∧
    (∀ j, U P Q (t*j) = U P Q t * U (V P Q t) (Q^t) j) ∧
    V P Q t ^ 2 - 4 * Q^t = (P^2-4*Q) * U P Q t ^ 2 := by
  obtain ⟨K,i,j,f,_⟩ := with_span P Q hp 1 (by decide)
  let a := (f.a:K)
  let b := (f.b:K)
  have s : (P:K) = a+b := f.sum
  have p : (Q:K) = a*b := f.prod
  have v := trace_formula a b s p t
  have q : ((Q^t:ℤ):K) = a^t*b^t := by rw [Int.cast_pow,p,mul_pow]
  have disc : ((P^2-4*Q:ℤ):K) = (a-b)^2 := by push_cast; rw [s,p]; ring
  have neq : a-b ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0)] at disc
    exact hp.2.2.2.1 (by exact_mod_cast disc)
  have u : (a-b) * (U P Q t:K) = a^t-b^t := LucasContact.binet a b s p t
  have mul (l) : U P Q (t*l) = U P Q t * U (V P Q t) (Q^t) l := by
    apply Int.cast_injective (α := K)
    rw [Int.cast_mul]
    apply mul_left_cancel₀ neq
    have bst : (a^t-b^t) * (U (V P Q t) (Q^t) l:K) = (a^t)^l-(b^t)^l :=
      LucasContact.binet _ _ v q l
    rw [← mul_assoc, u, bst, ← pow_mul, ← pow_mul]
    exact LucasContact.binet a b s p _
  have ds : V P Q t ^ 2 - 4 * Q^t = (P^2-4*Q) * U P Q t ^ 2 := by
    apply Int.cast_injective (α := K)
    rw [Int.cast_mul, disc, Int.cast_pow, ← mul_pow, u, Int.cast_sub, Int.cast_mul,
      Int.cast_pow, v, q]
    norm_num
    ring
  have nz (l) (pl : 0 < l) : U (V P Q t) (Q^t) l ≠ 0 := by
    intro h
    exact hp.2.2.2.2 (t*l) (Nat.mul_pos pt pl) (by rw [mul,h,mul_zero])
  have cop (l : ℕ) : IsCoprime (V P Q (l+1)) Q := by
    induction l with
    | zero => exact hp.2.2.1
    | succ l ih =>
      rw [V,sub_eq_add_neg,mul_comm Q,← neg_mul]
      exact (hp.2.2.1.mul_left ih).add_mul_right_left _
  refine ⟨⟨?_,pow_ne_zero _ hp.2.1,?_,?_,nz⟩,mul,ds⟩
  · simpa [U] using nz 2 (by decide)
  · obtain ⟨l,e⟩ := Nat.exists_eq_succ_of_ne_zero pt.ne'
    rw [e]
    exact (cop l).pow_right
  · rw [ds]
    exact mul_ne_zero hp.2.2.2.1 (pow_ne_zero _ (hp.2.2.2.2 _ pt))

#print axioms powerPair

/-- When all primes of t already divide m, the powered sequence at m
and the original sequence at tm have exactly the same primitive primes
off the discriminant, with the same multiplicities. -/
theorem powerWitness (hp : Admissible P Q) (pt : 0 < t) (hm : 1 < m)
    (supp : ∀ q, Nat.Prime q → q ∣ t → q ∣ m) (p : ℕ) (pr : LayerPrimitive.Prime p) :
    let good (A B : ℤ) (l : ℕ) := ¬(p:ℤ) ∣ A^2-4*B ∧
      (∀ j, 0 < j → j < l → ¬(p:ℤ) ∣ U A B j) ∧ (p:ℤ) ∣ U A B l
    (good P Q (t*m) ↔ good (V P Q t) (Q^t) m) ∧
    (good (V P Q t) (Q^t) m → ∀ i, (p:ℤ)^i ∣ U P Q (t*m) ↔
      (p:ℤ)^i ∣ U (V P Q t) (Q^t) m) := by
  intro good
  obtain ⟨_,mul,ds⟩ := powerPair hp pt
  have pm := Nat.zero_lt_of_lt hm
  have clean (d : ¬(p:ℤ) ∣ V P Q t ^ 2 - 4*Q^t) : ¬(p:ℤ) ∣ U P Q t := by
    intro h
    exact d (by rw [ds,sq (U P Q t)]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _)
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨d,first,hit⟩
    have free := first t pt (by simpa using Nat.mul_lt_mul_of_pos_left hm pt)
    rw [mul] at hit
    refine ⟨?_,?_,(pr.zsplit hit).resolve_left free⟩
    · rw [ds,sq (U P Q t)]
      exact fun h => (pr.zsplit ((pr.zsplit h).resolve_left d)).elim free free
    · intro j pj less h
      apply first (t*j) (Nat.mul_pos pt pj) (Nat.mul_lt_mul_of_pos_left less pt)
      rw [mul]
      exact dvd_mul_of_dvd_right h _
  · rintro ⟨d,first,hit⟩
    have hd : ¬(p:ℤ) ∣ P^2-4*Q :=
      fun h => d (by rw [ds]; exact dvd_mul_of_dvd_left h _)
    have yes : (p:ℤ) ∣ U P Q (t*m) := by rw [mul]; exact dvd_mul_of_dvd_right hit _
    refine ⟨hd,(maximal (Nat.mul_pos pt pm) pr hd yes).mpr ?_,yes⟩
    intro q hq qn h
    have qm := (Nat.prime_def.mpr hq).dvd_mul.mp qn |>.elim (supp q (Nat.prime_def.mpr hq)) id
    rw [Nat.mul_div_assoc t qm, mul] at h
    exact (maximal pm pr d hit).mp first q hq qm ((pr.zsplit h).resolve_left (clean d))
  · rintro ⟨d,_⟩ i
    rw [mul,← intpow,← intpow,Int.natAbs_mul]
    exact pr.cancel (mt cast_dvd.mp (clean d)) i

theorem powerOdd (hp : Admissible P Q) (pt : 0 < t) (hm : 1 < m)
    (supp : ∀ q, Nat.Prime q → q ∣ t → q ∣ m) :
    HasWitness P Q (t*m) ↔ HasWitness (V P Q t) (Q^t) m := by
  constructor
  · rintro ⟨p,r,pr,d,first,hit,off⟩
    obtain ⟨good,exactly⟩ := powerWitness hp pt hm supp p pr
    have h := good.mp ⟨d,first,dvd_trans (dvd_pow_self _ (by omega : 2*r+1 ≠ 0)) hit⟩
    exact ⟨p,r,pr,h.1,h.2.1,(exactly h _).mp hit,mt (exactly h _).mpr off⟩
  · rintro ⟨p,r,pr,d,first,hit,off⟩
    obtain ⟨good,exactly⟩ := powerWitness hp pt hm supp p pr
    have h := And.intro d (And.intro first
      (dvd_trans (dvd_pow_self _ (by omega : 2*r+1 ≠ 0)) hit))
    have g := good.mpr h
    exact ⟨p,r,pr,g.1,g.2.1,(exactly h _).mpr hit,mt (exactly h _).mp off⟩

#print axioms powerWitness
#print axioms powerOdd
end Granville
