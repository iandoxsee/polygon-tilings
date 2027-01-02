import Inherited30
namespace Granville.Digit30
open Audit28 Audit27 LayerPrimitive OldBound Finset ExceptionAudit Permutation29
variable {P Q R S X Y : ℤ} {n m p : ℕ} {f h : ℕ → ℤ}

private theorem raw_u (hn : 12<n) (pr : LayerPrimitive.Prime p)
    (off : ¬p ∣ n) (np : ¬(p:ℤ) ∣ P) (law : ∀ j, (p:ℤ) ∣ U P Q j ↔ n ∣ j) (x : (p:ℤ) ∣ X-Q) (y : (p:ℤ) ∣ Y-Q) (k : ℕ) :
    (p:ℤ)^k ∣ U P Y n - U P X n ↔ (p:ℤ)^k ∣ Y-X := by
  have sm : (p:ℤ) ∣ Y-X := by simpa using dvd_sub y x
  refine ⟨?_, fun h => ?_⟩
  swap
  · rw [← Nat.cast_pow] at h ⊢
    exact congr_Q P X Y h n
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  intro d
  obtain ⟨E,e⟩ := taylor_Q P X (Y-X) j
  rw [add_sub_cancel, mul_comm (Y-X)] at e
  have high := dvd_mul_of_dvd_right d (P^2-4*X)
  rw [e] at high
  refine (cancel_int pr ?_ k).mp high
  intro bad
  have z : (p:ℤ) ∣ U P X (j+1) := by
    simpa using dvd_add (congr_Q P Q X x (j+1)) ((law _).mpr (dvd_refl _))
  have b := dvd_sub bad (dvd_mul_of_dvd_left sm E)
  rw [add_sub_cancel_right] at b
  have v := dvd_add b (dvd_mul_of_dvd_right z (2*j))
  rw [sub_add_cancel] at v
  have prev : ¬ (p:ℤ) ∣ U P X j := by
    intro r
    have a : (p:ℤ) ∣ U P Q j := by simpa using dvd_sub r (congr_Q P Q X x j)
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((law j).mp a)
  have w := (pr.zsplit ((pr.zsplit v).resolve_right prev)).resolve_right np
  apply off
  exact_mod_cast w

theorem raw_layer (hn : 12<n) (pr : Nat.Prime p)
    (off : ¬p ∣ n) (np : ¬(p:ℤ) ∣ P) (rank : ∀ j, (p:ℤ) ∣ U P Q j ↔ n ∣ j) (s : Signed P Q f) (t : Signed P S h)
    (sm : (p:ℤ) ∣ S-Q) (k : ℕ) :
    (p:ℤ)^k ∣ h n - f n ↔ (p:ℤ)^k ∣ S-Q := by
  have free (j q : ℕ) (r : Nat.Prime q) (d : q ∣ p^j) (i : ℕ) (i0 : 0 < i) (lt : i < n) :
      ¬ (q:ℤ) ∣ U P Q i := by
    have eq := (Nat.prime_def.mp pr).2 q (r.dvd_of_dvd_pow d)
    rw [eq.resolve_left r.ne_one]
    exact fun z => Nat.not_dvd_of_pos_of_lt i0 lt ((rank i).mp z)
  have law := raw_u hn (Nat.prime_def.mp pr) off np rank
    (show (p:ℤ) ∣ Q-Q by simp) sm
  have tr (j : ℕ) (step : (p:ℤ)^j ∣ S-Q) :
      (p:ℤ)^j ∣ earlier h n - earlier f n := by
    rw [← Nat.cast_pow] at step ⊢
    exact transportRaw (free j) s t step
  have eq : U P S n - U P Q n =
      (h n-f n)*earlier h n + f n*(earlier h n-earlier f n) := by
    rw [split_signed t (by omega), split_signed s (by omega)]
    ring
  have fp : (p:ℤ) ∣ f n := by
    have v := (rank n).mpr (dvd_refl n)
    rw [split_signed s (by omega)] at v
    have cp := unitRaw (by simpa using free 1) s (le_refl n)
    exact cp.dvd_of_dvd_mul_right v
  constructor
  · induction k with
    | zero => simp
    | succ k ih =>
      intro d
      apply (law _).mp
      rw [eq]
      refine dvd_add (dvd_mul_of_dvd_left d _) ?_
      rw [pow_succ']
      exact mul_dvd_mul fp (tr k (ih (dvd_trans (pow_dvd_pow _ (by omega)) d)))
  intro d
  have u := (law k).mpr d
  rw [eq] at u
  have e := dvd_sub u (dvd_mul_of_dvd_right (tr k d) (f n))
  rw [add_sub_cancel_right] at e
  have cp := unitRaw (by simpa using free 1) s (le_refl n)
  have cp' : IsCoprime (p:ℤ) (earlier h n) := by
    obtain ⟨x,ex⟩ := transportRaw (by simpa using free 1) s t sm
    rw [show earlier h n=earlier f n+x*p by linarith]
    exact cp.add_mul_right_right _
  exact (cp'.pow_left (m:=k)).dvd_of_dvd_mul_right e


def dilate (f : ℕ → ℤ) (r : ℤ) (j : ℕ) := r^j.totient*f j

lemma scale_signed (s : Signed P Q f) (r : ℤ) :
    Signed (P*r) (Q*r^2) (dilate f r) := by
  intro j hj
  have sum := sum_erase_add _ Nat.totient
    (show 1 ∈ j.divisors from Nat.mem_divisors.mpr ⟨one_dvd _,hj.ne'⟩)
  rw [Nat.sum_totient,Nat.totient_one] at sum
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp only [dilate,prod_mul_distrib,prod_pow_eq_pow_sum,Nat.add_right_cancel sum]
  rw [Audit28.scale,s _ hj]

/-- Both coefficients may vary. The valuation of the determinant equals
that of the difference after homogenizing the signed primitive layers. -/
theorem projective (hp : Admissible P Q) (hr : Admissible R S)
    (hn : 12<n) (pr : Nat.Prime p) (hit : p ∣ payload P Q n)
    (s : Signed P Q f) (t : Signed R S h)
    (sm : (p:ℤ) ∣ S*P^2-Q*R^2) (k : ℕ) :
    (p:ℤ)^k ∣ P^n.totient * h n - R^n.totient * f n ↔
      (p:ℤ)^k ∣ S*P^2-Q*R^2 := by
  have pp : LayerPrimitive.Prime p := Nat.prime_def.mp pr
  obtain ⟨off,np,_,law⟩ := prime_data hp hn pp hit
  have nr := off_R hr pp np sm
  have sc := scale_signed s R
  have tc := scale_signed t P
  rw [mul_comm R P] at tc
  refine raw_layer hn pr off (fun v => (pp.zsplit v).elim np nr) ?_ sc tc sm k
  intro j
  cases j with
  | zero => simp [U]
  | succ i =>
    rw [Audit28.scale]
    have non : ¬(p:ℤ) ∣ R^i := by
      rw [← cast_dvd,Int.natAbs_pow]
      exact pp.powfree (mt cast_dvd.mp nr) i
    exact ⟨fun v => (law _).mp ((pp.zsplit v).resolve_left non),
      fun d => dvd_mul_of_dvd_right ((law _).mpr d) _⟩

#print axioms scale_signed
#print axioms projective
end Granville.Digit30
