import FirstPrimes.IntervalSum

namespace FirstPrimes.SieveInterval
open FirstPrimes.IntervalSum FirstPrimes.LeafParity FirstPrimes.Centered
open FirstPrimes.TransferBits FirstPrimes.MobiusParity Finset

def sift (v : ℕ) (ps : List ℕ) (x : ℤ) :=
  ∑ i ∈ range v with ps.prod.Coprime i, strip v x i

theorem away {p : ℕ} (hp : p.Prime) {ps : List ℕ} (pn : p ∉ ps)
    (all : ∀ q ∈ ps, Nat.Prime q) : ps.prod.Coprime p := by
  induction ps with
  | nil => simp
  | cons q ps ih =>
    simp only [List.mem_cons,not_or] at pn
    have hq := all q (by simp)
    rw [List.prod_cons,Nat.coprime_mul_iff_left,hq.coprime_iff_not_dvd,
        Nat.prime_dvd_prime_iff_eq hq hp]
    exact ⟨Ne.symm pn.1,ih pn.2 (fun r h => all r (by simp [h]))⟩

theorem split_prime (p v : ℕ) (ps : List ℕ) (hp : p.Prime)
    (co : ps.prod.Coprime p) (x : ℤ) :
    sift (p*v) (p::ps) x = sift (p*v) ps x - sift v ps x := by
  have mult : (∑ i ∈ range v with ps.prod.Coprime i, strip v x i) =
      ∑ j ∈ range (p*v) with p ∣ j ∧ ps.prod.Coprime j, strip (p*v) x j := by
    refine sum_bij (fun i _ => p*i) ?_ ?_ ?_ ?_
    · simp only [mem_filter,mem_range,Nat.mul_lt_mul_left hp.pos,Nat.coprime_mul_iff_right,
        true_and,dvd_mul_right]
      exact fun _ h => ⟨h.1,co,h.2⟩
    · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he
    · intro j hj
      obtain ⟨hl,⟨i,rfl⟩,hi⟩ := mem_filter.mp hj
      exact ⟨i,mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_left hp.pos).mp (mem_range.mp hl)),
         (Nat.coprime_mul_iff_right.mp hi).2⟩,rfl⟩
    · intro i _
      have w : window (p*v) (p*i) ↔ window v i := by
        unfold window
        rw [mul_left_comm 6 p,mul_left_comm 2 p,Nat.mul_lt_mul_left hp.pos,Nat.mul_lt_mul_left hp.pos]
      simp only [strip,w,IntervalSum.val,Nat.cast_mul,mul_div_mul_left _ _ (by exact_mod_cast hp.ne_zero : (p:ℚ) ≠ 0)]
  unfold sift
  rw [mult,sum_filter,sum_filter,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [List.prod_cons,Nat.coprime_mul_iff_left,hp.coprime_iff_not_dvd]
  by_cases h : p ∣ i <;> simp [h]

variable {k : ℕ} {ps : List ℕ} {x : ℤ}

def total (k : ℕ) (ps : List ℕ) (x d z : ℤ) :=
  alt (primes ps) (weighted (dataAt k x d)) z

theorem exact_sum (hk : 0 < k) (odd : Odd k) (h : Prim k x 3)
    (hp : ∀ p ∈ ps, Nat.Prime p) (nd : ps.Nodup) (v : ℕ) (z : ℤ)
    (eq : (k:ℤ) = z*v) (dvd : ps.prod ∣ v) :
    ((total k ps x 3 z - 3*total k ps x 1 z : ℤ) : ℚ) = 2*(k:ℚ)^2*sift v ps x := by
  induction ps generalizing z v with
  | nil =>
    have hv : 0 < v := by by_contra! hn;rw [show v=0 by omega] at eq;simp at eq;omega
    have vd : v ∣ k := Int.natCast_dvd_natCast.mp (eq ▸ dvd_mul_left _ _)
    have e : (k : ℚ) = z*v := by exact_mod_cast eq
    simp only [total,primes,List.map_nil,alt,weighted,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      values hk (leaf odd h) z v hv eq,values hk (leaf odd (one k x)) z v hv eq,
      sift,List.prod_nil]
    rw [show (range v).filter (fun i => Nat.Coprime 1 i) = range v by
      ext i; rw [mem_filter];exact and_iff_left (Nat.coprime_one_left i)]
    change (z:ℚ)*(k*delta v x 3) - 3*(z*(k*delta v x 1)) = _
    rw [e]
    linear_combination (z:ℚ)^2*v*IntervalSum.single v (Odd.of_dvd_nat odd vd) x
  | cons p ps ih =>
    obtain ⟨pn,nd'⟩ := List.nodup_cons.mp nd
    have pp := hp p (by simp)
    have hp' : ∀ q ∈ ps, Nat.Prime q := fun q hq => hp q (by simp [hq])
    rw [List.prod_cons] at dvd
    obtain ⟨m,rfl⟩ := dvd
    rw [mul_assoc p]
    let w := ps.prod*m
    have eq' : (k:ℤ) = z*↑(p*w) := by simpa [w,mul_assoc] using eq
    have h0 := ih hp' nd' (p*w) z eq' (dvd_mul_of_dvd_right (dvd_mul_right _ m) p)
    have h1 := ih hp' nd' w (p*z) (by rw [eq',Nat.cast_mul];ring) (dvd_mul_right _ m)
    rw [split_prime _ _ _ pp (away pp pn hp')]
    simp only [total,primes,List.map_cons,alt,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at h0 h1 ⊢
    unfold w at *
    linear_combination h0 - h1

end FirstPrimes.SieveInterval
