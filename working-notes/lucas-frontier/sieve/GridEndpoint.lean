import GridFactor
import GridRows
import GridFullSum
import GridConclusion

/-! The full prefix vanishes at a conductor with at least two primes.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
open Finset
variable (K : Type*) [Field K] [CharP K 2] {N p r : ℕ}

def maskSum (T : Finset ℕ) (n a : ℕ) : K :=
  ∑ j ∈ Ico 1 (n/2+1), if ∀ t ∈ T, ¬ t ∣ j then W K n (a*j%n) else 0

theorem peel (a : ℕ) (T : Finset ℕ) (ho : Odd N) (hp : p.Prime) (hd : p ∣ N)
    (ht : p ∉ T) (pr : ∀ t ∈ T, Nat.Prime t) :
    maskSum K (insert p T) N a = maskSum K T N a + maskSum K T (N/p) a := by
  have po := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr ho).of_dvd_right hd)
  have iden : maskSum K T (N/p) a =
      ∑ j ∈ (Ico 1 (N/2+1)).filter (fun j => p ∣ j),
        if ∀ t ∈ T, ¬ t ∣ j then W K N (a*j%N) else 0 := by
    unfold maskSum
    have length : N/p/2=N/2/p := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul, mul_comm p]
    refine sum_bij (fun j _ => p*j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_Ico,length,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hp.pos] at hj
      simp only [mem_filter,mem_Ico,Nat.lt_succ_iff]
      exact ⟨⟨Nat.mul_pos hp.pos hj.1, by rw [mul_comm]; exact hj.2⟩, dvd_mul_right _ _⟩
    · intro i _ j _ eq
      exact Nat.eq_of_mul_eq_mul_left hp.pos eq
    · intro j hj
      simp only [mem_filter,mem_Ico,Nat.lt_succ_iff] at hj
      obtain ⟨⟨hj,le⟩,k,rfl⟩ := hj
      refine ⟨k,?_,rfl⟩
      simp only [mem_Ico,length,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hp.pos]
      exact ⟨Nat.pos_of_mul_pos_left hj,by rw [mul_comm]; exact le⟩
    · intro j _
      have h : (∀ t ∈ T, ¬ t ∣ p*j) ↔ ∀ t ∈ T, ¬ t ∣ j := by
        refine forall_congr' fun t => forall_congr' fun tt => ?_
        have co := (Nat.coprime_primes (pr t tt) hp).mpr (show t ≠ p by rintro rfl; contradiction)
        rw [co.dvd_mul_left]
      have aux := scaleW K po (N/p) (a*j)
      rw [Nat.mul_div_cancel' hd, mul_left_comm p] at aux
      simp only [h,aux]
  rw [iden,sum_filter]
  unfold maskSum
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  by_cases h : p ∣ j <;> simp [h,CharTwo.add_self_eq_zero]

theorem survivesDivision {s : ℕ} (hd : s ∣ N) (hp : p.Prime) (hs : s.Prime)
    (ne : s ≠ p) (dp : p ∣ N) : p ∣ N/s :=
  (Nat.dvd_div_iff_mul_dvd hd).mpr (((Nat.coprime_primes hs hp).mpr ne).mul_dvd_of_dvd_of_dvd hd dp)

theorem zeroMask (a : ℕ) (T : Finset ℕ) (hp : p.Prime) (hr : r.Prime)
    (ne : p ≠ r) (pp : p ∉ T) (rr : r ∉ T)
    (pr : ∀ t ∈ T, Nat.Prime t)
    (base : ∀ n : ℕ, Odd n → p ∣ n → r ∣ n →
        (maskSum K ∅ n a + maskSum K ∅ (n/r) a) +
        (maskSum K ∅ (n/p) a + maskSum K ∅ (n/p/r) a) = 0)
    (ho : Odd N) (dp : p ∣ N) (dr : r ∣ N) (dv : ∀ t ∈ T, t ∣ N) :
    maskSum K (insert p (insert r T)) N a = 0 := by
  induction T using Finset.induction_on generalizing N with
  | empty =>
    have ho' := Nat.coprime_two_left.mp
      ((Nat.coprime_two_left.mpr ho).of_dvd_right (Nat.div_dvd_of_dvd dp))
    rw [peel K a _ ho hp dp (by simp [ne]) (by simpa using hr),
        peel K a _ ho hr dr (by simp) (by simp),
        peel K a _ ho' hr (survivesDivision dp hr hp ne dr) (by simp) (by simp)]
    exact base N ho dp dr
  | @insert s T hs ih =>
    have hs' : Nat.Prime s := pr s (by simp)
    have hd : s ∣ N := dv s (by simp)
    simp only [mem_insert, not_or] at pp rr
    have dis : s ∉ insert p (insert r T) := by simp [hs,Ne.symm pp.1,Ne.symm rr.1]
    have ht : ∀ t ∈ T, Nat.Prime t := fun t h => pr t (mem_insert_of_mem h)
    have ha : ∀ t ∈ insert p (insert r T), Nat.Prime t := by
      simp only [forall_mem_insert]; exact ⟨hp,hr,ht⟩
    have ho' := Nat.coprime_two_left.mp
      ((Nat.coprime_two_left.mpr ho).of_dvd_right (Nat.div_dvd_of_dvd hd))
    rw [insert_comm r s, insert_comm p s, peel K a _ ho hs' hd dis ha]
    have hdiv : ∀ t ∈ T, t ∣ N := fun t h => dv t (mem_insert_of_mem h)
    rw [ih pp.2 rr.2 ht ho dp dr hdiv,zero_add]
    apply ih pp.2 rr.2 ht ho' (survivesDivision hd hp hs' (Ne.symm pp.1) dp)
      (survivesDivision hd hr hs' (Ne.symm rr.1) dr)
    intro t h
    exact survivesDivision hd (ht t h) hs' (by rintro rfl; contradiction) (hdiv t h)

omit [CharP K 2] in
theorem mask_eq (a : ℕ) (h : N ≠ 0) :
    F K N (N/2) a = maskSum K N.primeFactors N a := by
  have cop (j : ℕ) : N.Coprime j ↔ ∀ t ∈ N.primeFactors, ¬ t ∣ j := by
    constructor
    · intro c t ht
      obtain ⟨pt,dt,_⟩ := Nat.mem_primeFactors.mp ht
      exact pt.coprime_iff_not_dvd.mp (c.of_dvd_left dt)
    · exact fun hs => Nat.coprime_of_dvd fun t pt dt =>
        hs t (Nat.mem_primeFactors.mpr ⟨pt,dt,h⟩)
  rw [F_row]
  unfold row positions maskSum
  simp only [sum_filter,cop]

theorem emptyValue {n : ℕ} (ho : Odd n) (a : ℕ) :
    maskSum K ∅ n a = (↑((n/n.gcd a+1)/4) : K) := by
  simp [maskSum, fullHalfIco K ho]

theorem endpointOfFour (a : ℕ) (ho : Odd N) (hp : p.Prime) (hr : r.Prime)
    (ne : p ≠ r) (dp : p ∣ N) (dr : r ∣ N)
    (four : ∀ n : ℕ, Odd n → p ∣ n → r ∣ n →
       let f := fun j : ℕ => (↑((j/j.gcd a+1)/4) : K)
       f n + f (n/r) + (f (n/p) + f (n/p/r)) = 0) :
    F K N (N/2) a = 0 := by
  let T := (N.primeFactors.erase p).erase r
  have h1 : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,dp,ho.pos.ne'⟩
  have h2 : r ∈ N.primeFactors.erase p := mem_erase.mpr
    ⟨ne.symm,Nat.mem_primeFactors.mpr ⟨hr,dr,ho.pos.ne'⟩⟩
  have ht (t : ℕ) (h : t ∈ T) : Nat.Prime t ∧ t ∣ N ∧ N ≠ 0 :=
    Nat.mem_primeFactors.mp (mem_of_mem_erase (mem_of_mem_erase h))
  have hi : insert p (insert r T) = N.primeFactors := by
    unfold T
    rw [insert_erase h2,insert_erase h1]
  rw [mask_eq K a ho.pos.ne',← hi]
  refine zeroMask K a T hp hr ne (by simp [T]) (by simp [T])
      (fun t h => (ht t h).1) ?_ ho dp dr (fun t h => (ht t h).2.1)
  intro n hn hpn hrn
  have op := Nat.coprime_two_left.mp
    ((Nat.coprime_two_left.mpr hn).of_dvd_right (Nat.div_dvd_of_dvd hpn))
  have orr := Nat.coprime_two_left.mp
    ((Nat.coprime_two_left.mpr hn).of_dvd_right (Nat.div_dvd_of_dvd hrn))
  have opr := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr op).of_dvd_right
    (Nat.div_dvd_of_dvd (survivesDivision hpn hr hp ne hrn)))
  rw [emptyValue K hn,emptyValue K op,emptyValue K orr,emptyValue K opr]
  exact four n hn hpn hrn

theorem fullZero (a : ℕ) (ho : Odd N) (hp : p.Prime) (hr : r.Prime)
    (ne : p ≠ r) (dp : p ∣ N) (dr : r ∣ N) :
    F K N (N/2) a = 0 := by
  apply endpointOfFour K a ho hp hr ne dp dr
  intro n hn dp' dr'
  dsimp only
  rw [← add_assoc,add_right_comm _ _ (↑((n/p/(n/p).gcd a+1)/4) : K)]
  exact fourTerms K a hn hp hr ne dp' dr'

theorem exclusionMixed {M Q : ℕ} (ho : Odd N) (hN : N=M*Q) (cop : M.Coprime Q)
    (base : ∀ d, SameSupport N d → (∀ s, ¬ repeated d s) →
      ExtremeOnly K d (strip Q d))
    (grid : ∀ d, SameSupport N d → ∀ s, repeated d s →
      (∀ t, repeated d t → s=t) → GridExcludes K d (strip Q d) s 0)
    (u : ℕ → ℕ → ℕ) (hp : repeated N p)
    (hr : r.Prime) (ne : p ≠ r) (dr : r ∣ N)
    (topTests : (∀ t, repeated N t → p=t) → GridExcludes K N M p (D K N u))
    (nonzero : ¬Meets N M (D K N u) 0) :
    ∀ k, 2*k<N → ¬Meets N M (F K N k) (D K N u) := by
  refine arithmeticExclusion ho hN cop base grid u hp topTests ?_ nonzero
  have dp : p ∣ N := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp.2
  intro a _ _
  rw [fullZero K a ho hp.1 hr ne dp dr,fullZero K (a+M) ho hp.1 hr ne dp dr]
  rfl

end FirstPrimes.Spacing
