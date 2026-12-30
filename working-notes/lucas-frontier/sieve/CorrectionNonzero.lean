import CorrectionSingle

/-! The target of the divisor correction is never the zero vector.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
open Finset
variable {K : Type*} [Field K] [CharP K 2] {N M q : ℕ} {u : ℕ → ℕ → ℕ}

def squarefreePart (N : ℕ) := ∏ p ∈ N.primeFactors, p

lemma partSquarefree (N : ℕ) : Squarefree (squarefreePart N) := by
  unfold squarefreePart
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb ne
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
        (Nat.prime_of_mem_primeFactors hb)).mpr ne)
  · intro p hp
    exact (Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp)).squarefree

lemma goodPart (hn : 0<N) : Good N (N/squarefreePart N) := by
  let m := squarefreePart N
  have hm : m ∣ N := Nat.prod_primeFactors_dvd N
  have mp := Nat.pos_of_dvd_of_pos hm hn
  intro h hd
  have hp := Nat.pos_of_dvd_of_pos hd hn
  have k : N/h ∣ m ↔ N/m ∣ h := by
    rw [Nat.div_dvd_iff_dvd_mul hd hp, Nat.div_dvd_iff_dvd_mul hm mp, mul_comm h]
  constructor
  · intro hf
    apply k.mp
    have sub := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hn.ne'
    have hx := Finset.prod_dvd_prod_of_subset _ _ (fun i : ℕ => i) sub
    rwa [Nat.prod_primeFactors_of_squarefree hf] at hx
  · intro hl
    exact Squarefree.squarefree_of_dvd (k.mpr hl) (partSquarefree N)

/-- Every prime q ≥ 5 dividing an odd conductor gives a discrepancy along
every positive period dividing N/q. Other prime factors need not be smaller. -/
theorem nonzeroD (hu : ValidInverse N u) (ho : Odd N) (prime : q.Prime)
    (large : 5≤q) (dq : q ∣ N) (dv : M ∣ N/q) : ¬ Meets N M (D K N u) 0 := by
  let m := squarefreePart N
  let L := N/m
  have hn := ho.pos
  have good : Good N L := goodPart hn
  have hm : m ∣ N := Nat.prod_primeFactors_dvd N
  have eq : N=L*m := (Nat.div_mul_cancel hm).symm
  have sf : Squarefree m := partSquarefree N
  have qm : q ∣ m := Finset.dvd_prod_of_mem (fun i : ℕ => i)
    (Nat.mem_primeFactors.mpr ⟨prime,dq,hn.ne'⟩)
  have cp := Nat.coprime_two_left.mpr ho
  by_cases e : L=1
  · have en : N=m := by rw [eq,e,one_mul]
    have an := (Nat.mul_div_cancel' dq).symm
    have cs : q.Coprime (N/q) := Nat.coprime_of_squarefree_mul (by rwa [← an,en])
    rw [e] at good
    exact squarefreeChange hu good an cs (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dq) hn)
      prime large (Nat.coprime_two_left.mp (cp.of_dvd_right dq)) dv
  have ld : L ∣ N := Nat.div_dvd_of_dvd hm
  have ol := Nat.coprime_two_left.mp (cp.of_dvd_right ld)
  have od : L%2=1 := Nat.odd_iff.mp ol
  have lp : 0<L := ol.pos
  have hl : 2<L := by omega
  let R := m.gcd L
  let S := m/R
  have rm : R ∣ m := Nat.gcd_dvd_left _ _
  have rl : R ∣ L := Nat.gcd_dvd_right _ _
  have rs : R*S=m := Nat.mul_div_cancel' rm
  have an : N=L*R*S := by rw [mul_assoc,rs]; exact eq
  have rpos := Nat.pos_of_dvd_of_pos rl ol.pos
  have spos : 0<S := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd rm)
    (Nat.pos_of_dvd_of_pos hm hn)
  have cs : S.Coprime L := Nat.coprime_div_gcd_of_squarefree sf ol.pos.ne'
  have ca : (L*R).Coprime S := Nat.coprime_mul_iff_left.mpr ⟨cs.symm,cs.symm.of_dvd_left rl⟩
  have or' := Nat.coprime_two_left.mp (cp.of_dvd_right (rl.trans ld))
  by_cases qr : q ∣ R
  · apply repeatNonzero hu good an ca spos ol or' hl rl
      (Squarefree.squarefree_of_dvd rm sf) prime qr
    have he : N/q = L*(R/q)*S := by
      apply Nat.div_eq_of_eq_mul_left prime.pos
      rw [an,mul_right_comm _ S q,mul_assoc L (R/q),Nat.div_mul_cancel qr]
    rwa [← he]
  have qs : q ∣ S := (prime.dvd_mul.mp (show q ∣ R*S by rwa [rs])).resolve_left qr
  have ql : ¬q ∣ L := fun hd => qr (Nat.dvd_gcd qm hd)
  have cq := prime.coprime_iff_not_dvd.mpr (show ¬q ∣ L*R from fun h =>
    qr ((prime.dvd_mul.mp h).resolve_left ql))
  have aq : N=L*R*q*(S/q) := by rw [mul_assoc,Nat.mul_div_cancel' qs]; exact an
  have qc : q.Coprime (S/q) :=
    Nat.coprime_of_squarefree_mul (by
      rw [Nat.mul_div_cancel' qs]
      exact Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd rm) sf)
  have cc := Nat.coprime_mul_iff_left.mpr ⟨ca.of_dvd_right (Nat.div_dvd_of_dvd qs),qc⟩
  apply singleChange hu good aq cc (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd qs) spos)
    ho hl rl rpos prime cq
  have he : N/q = L*R*(S/q) := by rw [an,Nat.mul_div_assoc _ qs]
  rwa [← he]

end FirstPrimes.Spacing
