import Audit28

namespace Granville.Audit28
open LayerPrimitive ExceptionAudit Audit27
variable {P Q R S : ℤ} {n p k : ℕ}

/-- Taylor expansion in the second coefficient with the discriminant cleared. -/
lemma taylor_Q (P Q x : ℤ) (j : ℕ) :
    ∃ E : ℤ, (P^2-4*Q) * (U P (Q+x) (j+1) - U P Q (j+1)) =
      x * (((j:ℤ)+1)*P*U P Q j - 2*j*U P Q (j+1) + x*E) := by
  match j with
  | 0 => exact ⟨0,by simp [U]⟩
  | 1 => exact ⟨0,by simp [U]⟩
  | j+2 =>
    obtain ⟨A,hA⟩ := taylor_Q P Q x j
    obtain ⟨B,hB⟩ := taylor_Q P Q x (j+1)
    refine ⟨P*B-(Q+x)*A-(((j:ℤ)+1)*P*U P Q j - 2*j*U P Q (j+1)),?_⟩
    rw [recU (j+1),recU (j+1) (Q:=Q)]
    push_cast at hB ⊢
    rw [recU j (Q:=Q)] at hB ⊢
    linear_combination P*hB - (Q+x)*hA

lemma scale (P Q r : ℤ) (j : ℕ) :
    U (P*r) (Q*r^2) (j+1) = r^j * U P Q (j+1) := by
  match j with
  | 0 => simp [U]
  | 1 => simp [U];ring
  | j+2 =>
    rw [recU (j+1),recU (j+1) (Q:=Q),scale P Q r (j+1),scale P Q r j]
    ring

lemma cancel_int (pr : LayerPrimitive.Prime p) {a b : ℤ}
    (na : ¬(p:ℤ) ∣ a) (k : ℕ) :
    (p:ℤ)^k ∣ a*b ↔ (p:ℤ)^k ∣ b := by
  rw [← intpow,← intpow,Int.natAbs_mul,pr.cancel (mt cast_dvd.mp na)]

/-- Two Q values congruent modulo p hit the same high power at a
    nonramified simple rank only if the whole power divides their difference. -/
lemma unique_Q {j : ℕ} (pr : LayerPrimitive.Prime p)
    (nj : ¬(p:ℤ) ∣ ((j:ℤ)+1)) (np : ¬(p:ℤ) ∣ P)
    (prev : ¬(p:ℤ) ∣ U P Q j)
    (orig : (p:ℤ) ∣ U P Q (j+1)) (sm : (p:ℤ) ∣ S-Q)
    (a : (p:ℤ)^k ∣ U P Q (j+1)) (b : (p:ℤ)^k ∣ U P S (j+1)) :
    (p:ℤ)^k ∣ S-Q := by
  obtain ⟨E,h⟩ := taylor_Q P Q (S-Q) j
  rw [add_sub_cancel, mul_comm (S-Q)] at h
  have high := dvd_mul_of_dvd_right (dvd_sub b a) (P^2-4*Q)
  rw [h] at high
  refine (cancel_int pr ?_ k).mp high
  intro bad
  have u := dvd_sub bad (dvd_mul_of_dvd_left sm E)
  rw [add_sub_cancel_right] at u
  have v := dvd_add u (dvd_mul_of_dvd_right orig (2*j))
  rw [sub_add_cancel] at v
  exact np ((pr.zsplit ((pr.zsplit v).resolve_right prev)).resolve_left nj)


lemma congr_Q (P Q S : ℤ) (sm : (p:ℤ) ∣ S-Q) (j : ℕ) :
    (p:ℤ) ∣ U P S j - U P Q j := by
  match j with
  | 0 => simp [U]
  | 1 => simp [U]
  | j+2 =>
    rw [recU j, recU j (Q:=Q)]
    convert dvd_sub (dvd_sub (dvd_mul_of_dvd_right (congr_Q P Q S sm (j+1)) P)
      (dvd_mul_of_dvd_right (congr_Q P Q S sm j) S)) (dvd_mul_of_dvd_left sm (U P Q j))
      using 1
    ring

lemma off_P (hp : Admissible P Q) (hn : 12<n)
    (pr : LayerPrimitive.Prime p) (hit : p ∣ payload P Q n) :
    ¬(p:ℤ) ∣ P := by
  have law := (prime_profile hp hn pr hit).2.1
  intro bad
  have h := (law 2).mp (by simpa [U] using bad)
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

lemma off_R (hr : Admissible R S) (pr : LayerPrimitive.Prime p)
    (np : ¬(p:ℤ) ∣ P) (sm : (p:ℤ) ∣ S*P^2-Q*R^2) :
    ¬(p:ℤ) ∣ R := by
  intro bad
  have h := dvd_add sm (dvd_mul_of_dvd_right (bad.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) Q)
  rw [sub_add_cancel] at h
  apply admissibleCp hr _ pr bad
  rw [sq] at h
  exact (pr.zsplit h).resolve_right (fun w => (pr.zsplit w).elim np np)

lemma transfer (pr : LayerPrimitive.Prime p)
    (np : ¬(p:ℤ) ∣ P) (nr : ¬(p:ℤ) ∣ R)
    (sm : (p:ℤ) ∣ S*P^2-Q*R^2) (j : ℕ) :
    (p:ℤ) ∣ U R S j ↔ (p:ℤ) ∣ U P Q j := by
  cases j with
  | zero => simp [U]
  | succ j =>
    have e := congr_Q (P*R) _ _ sm (j+1)
    rw [mul_comm P R,scale R S P j,mul_comm R P,scale P Q R j] at e
    have nz (X : ℤ) (x : ¬(p:ℤ) ∣ X) : ¬(p:ℤ) ∣ X^j := by
      rw [← cast_dvd,Int.natAbs_pow]
      exact pr.powfree (mt cast_dvd.mp x) _
    have cancel (A B : ℤ) (h : (p:ℤ) ∣ A-B) : (p:ℤ) ∣ A ↔ (p:ℤ) ∣ B :=
      ⟨fun a => by simpa using dvd_sub a h,fun b => by simpa using dvd_add h b⟩
    simpa only [pow_one] using (cancel_int pr (nz P np) (b:=U R S (j+1)) 1).symm.trans
      ((by simpa only [pow_one] using cancel _ _ e :
        (p:ℤ)^1 ∣ P^j*U R S (j+1) ↔ (p:ℤ)^1 ∣ R^j*U P Q (j+1)).trans
        (cancel_int pr (nz R nr) 1))

theorem unique_lift (hp : Admissible P Q) (hr : Admissible R S) (hn : 12<n)
    (pr : LayerPrimitive.Prime p) (hit : p ∣ payload P Q n)
    (sm : (p:ℤ) ∣ S*P^2-Q*R^2) (a : (p:ℤ)^k ∣ U P Q n)
    (b : (p:ℤ)^k ∣ U R S n) : (p:ℤ)^k ∣ S*P^2-Q*R^2 := by
  have pos : 0<n := by omega
  have np := off_P hp hn pr hit
  have nr := off_R hr pr np sm
  have law := (prime_profile hp hn pr hit).2.1
  obtain ⟨A,C,la,e⟩ := actual P Q pos (hp.2.2.2.2 n pos)
  have no := clean_off hp hn la pr (by rw [e];exact hit)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have prev : ¬(p:ℤ) ∣ U P Q j := fun h =>
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((law j).mp h)
  apply unique_Q (P:=P*R) (j:=j) pr _ _ _ _ sm
  · rw [scale P Q R]
    exact dvd_mul_of_dvd_right a _
  · rw [mul_comm P R,scale R S P]
    exact dvd_mul_of_dvd_right b _
  · intro bad
    apply no
    rw [← Int.natCast_dvd_natCast,Nat.cast_succ]
    exact bad
  · exact fun h => (pr.zsplit h).elim np nr
  · obtain ⟨i,ei⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    rw [ei,scale]
    rw [ei] at prev
    exact fun h => ((pr.zsplit h).resolve_right prev |> cast_dvd.mpr |>
      (fun t => by rw [Int.natAbs_pow] at t; exact pr.powfree (mt cast_dvd.mp nr) i t))
  · rw [scale]
    exact dvd_mul_of_dvd_right ((law _).mpr (dvd_refl _)) _

lemma transfer_power (pr : LayerPrimitive.Prime p)
    (np : ¬(p:ℤ) ∣ P) (sm : (p:ℤ)^k ∣ S*P^2-Q*R^2)
    (a : (p:ℤ)^k ∣ U P Q n) : (p:ℤ)^k ∣ U R S n := by
  cases n with
  | zero => simp [U]
  | succ j =>
    have e := congr_Q (p:=p^k) (P*R) _ _ (by rw [Nat.cast_pow];exact sm) (j+1)
    rw [Nat.cast_pow, mul_comm P R,scale R S P j,mul_comm R P,scale P Q R j] at e
    have nz : ¬(p:ℤ) ∣ P^j := by
      rw [← cast_dvd,Int.natAbs_pow]
      exact pr.powfree (mt cast_dvd.mp np) _
    apply (cancel_int pr nz k).mp
    simpa using dvd_add e (dvd_mul_of_dvd_right a (R^j))

lemma rank_transfer (hp : Admissible P Q) (hr : Admissible R S) (hn : 12<n)
    (pr : LayerPrimitive.Prime p) (hit : p ∣ payload P Q n)
    (sm : (p:ℤ) ∣ S*P^2-Q*R^2) :
    (¬(p:ℤ) ∣ R^2-4*S) ∧ (∀ j, (p:ℤ) ∣ U R S j ↔ n ∣ j) := by
  have pos : 0<n := by omega
  have np := off_P hp hn pr hit
  have nr := off_R hr pr np sm
  have law (j : ℕ) := (transfer pr np nr sm j).trans ((prime_profile hp hn pr hit).2.1 j)
  obtain ⟨A,C,la,e⟩ := actual P Q pos (hp.2.2.2.2 n pos)
  have no := clean_off hp hn la pr (by rw [e];exact hit)
  exact ⟨LucasDiscriminant.away pr (admissibleCp hr) pos no ((law n).mpr (dvd_refl _)),law⟩

/-- Every odd valuation of the determinant below the depth of the primitive
    hit produces a witness for the second pair, at exactly that valuation. -/
theorem odd_shell (hp : Admissible P Q) (hr : Admissible R S) (hn : 12<n)
    (pr : LayerPrimitive.Prime p) (a : p^(2*k+2) ∣ payload P Q n)
    (sm : (p:ℤ)^(2*k+1) ∣ S*P^2-Q*R^2)
    (stop : ¬(p:ℤ)^(2*k+2) ∣ S*P^2-Q*R^2) : HasWitness R S n := by
  have d := dvd_trans (dvd_pow_self p (by omega : 2*k+2≠0)) a
  have l := dvd_trans (dvd_pow_self (p:ℤ) (by omega : 2*k+1≠0)) sm
  have u := intpow.mp (((prime_profile hp hn pr d).1 _).mp a)
  obtain ⟨hd,law⟩ := rank_transfer hp hr hn pr d l
  exact ⟨p,k,pr,hd,fun j hj lt v => Nat.not_dvd_of_pos_of_lt hj lt ((law j).mp v),
    transfer_power pr (off_P hp hn pr d) sm (dvd_trans (pow_dvd_pow _ (by omega)) u),
    fun w => stop (unique_lift hp hr hn pr d l u w)⟩

/-- In a failed class modulo p, every other lift of Q/P² modulo p²
    supplies a primitive divisor to the first power, for every index n > 12. -/
theorem other_lifts (hp : Admissible P Q) (hr : Admissible R S) (hn : 12<n)
    (fail : ¬HasWitness P Q n) (pr : LayerPrimitive.Prime p)
    (hit : p ∣ payload P Q n) (sm : (p:ℤ) ∣ S*P^2-Q*R^2)
    (stop : ¬(p:ℤ)^2 ∣ S*P^2-Q*R^2) : NewPrime R S n := by
  have sqr : Square (payload P Q n) := by
    by_contra bad
    exact fail ((clean_iff hp hn).mpr bad)
  obtain ⟨y,ey⟩ := sqr
  have strong : p^2 ∣ payload P Q n := by
    rw [ey] at hit ⊢
    have py := (pr.split hit).elim id id
    rw [sq]
    exact Nat.mul_dvd_mul py py
  obtain ⟨hd,law⟩ := rank_transfer hp hr hn pr hit sm
  have u := intpow.mp (((prime_profile hp hn pr hit).1 _).mp strong)
  apply new_prime (by omega)
  exact ⟨p,pr,hd,fun j hj lt v => Nat.not_dvd_of_pos_of_lt hj lt ((law j).mp v),
    (law n).mpr (dvd_refl _),fun w => stop (unique_lift hp hr hn pr hit sm u w)⟩

#print axioms unique_lift
#print axioms odd_shell
#print axioms other_lifts



/-- Collapse all primitive-prime restrictions simultaneously. -/
theorem square_spacing (hp : Admissible P Q) (hr : Admissible R S) (hn : 12<n)
    (fail : ¬HasWitness P Q n) (other : ¬NewPrime R S n)
    (A : Finset ℕ) (primes : ∀ p ∈ A, Nat.Prime p ∧ p ∣ payload P Q n)
    (sm : (∏ p ∈ A, (p:ℤ)) ∣ S*P^2-Q*R^2) :
    (∏ p ∈ A, (p:ℤ))^2 ∣ S*P^2-Q*R^2 := by
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro p hm q hq ne
    change IsCoprime ((p:ℤ)^2) ((q:ℤ)^2)
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_pow,Int.natAbs_pow,
        Int.natAbs_natCast,Int.natAbs_natCast]
    exact Nat.coprime_pow_primes _ _ (primes p hm).1 (primes q hq).1 ne
  intro p h
  obtain ⟨pr,hit⟩ := primes p h
  have one := dvd_trans (Finset.dvd_prod_of_mem (fun q : ℕ => (q:ℤ)) h) sm
  by_contra no
  exact other (other_lifts hp hr hn fail (Nat.prime_def.mp pr) hit one no)

/-- In a fixed residue class of the normalized coefficient, the next
    different potential failure is separated by at least the squared modulus. -/
theorem spacing_witness (hp : Admissible P Q) (hr : Admissible R S) (hn : 12<n)
    (fail : ¬HasWitness P Q n) (A : Finset ℕ)
    (primes : ∀ p ∈ A, Nat.Prime p ∧ p ∣ payload P Q n)
    (sm : (∏ p ∈ A, (p:ℤ)) ∣ S*P^2-Q*R^2)
    (ne : S*P^2 ≠ Q*R^2)
    (small : (S*P^2-Q*R^2).natAbs < (∏ p ∈ A, p)^2) : NewPrime R S n := by
  by_contra bad
  have div := square_spacing hp hr hn fail bad A primes sm
  rw [← Nat.cast_prod, ← Nat.cast_pow, ← cast_dvd] at div
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)) small div

#print axioms square_spacing
#print axioms spacing_witness
end Granville.Audit28

