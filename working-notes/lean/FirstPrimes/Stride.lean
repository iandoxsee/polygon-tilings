import FirstPrimes.Unrestricted

/-! A primitive divisor at mn descends to the term at n in the sequence
sampled with stride m. No restriction on the prime support of m. -/
namespace FirstPrimes.Stride
open FirstPrimes.Lucas FirstPrimes.LucasTarget
variable {P C : ℤ} {p n m : ℕ}

theorem forward (hm : 0 < m) (hn : 1 < n) (h : PrimitiveAt P C p (m*n)) :
    PrimitiveAt (V P C m) (-(-C)^m) p n ∧
    ∀ k : ℕ, (p:ℤ)^k ∣ U P C (m*n) ↔ (p:ℤ)^k ∣ U (V P C m) (-(-C)^m) n := by
  obtain ⟨hp,hd,hpU,old⟩ := h
  have absent := old m hm (by simpa using Nat.mul_lt_mul_of_pos_left hn hm)
  have prime := Nat.prime_iff_prime_int.mp hp
  rw [U_mul] at hpU
  refine ⟨⟨hp,?_,(prime.dvd_or_dvd hpU).resolve_left absent,?_⟩,?_⟩
  · rw [sampled_discriminant]
    exact fun d => absent (prime.dvd_of_dvd_pow ((prime.dvd_or_dvd d).resolve_left hd))
  · intro i hi lt hit
    apply old (m*i) (Nat.mul_pos hm hi) (Nat.mul_lt_mul_of_pos_left lt hm)
    rw [U_mul]
    exact dvd_mul_of_dvd_right hit _
  · intro k
    rw [U_mul]
    exact ⟨prime.pow_dvd_of_dvd_mul_left k absent, fun d => dvd_mul_of_dvd_right d _⟩

theorem odd_forward (hm : 0 < m) (hn : 1 < n) (h : OddAt P C p (m*n)) :
    OddAt (V P C m) (-(-C)^m) p n := by
  obtain ⟨hp,k,d,nd⟩ := h
  obtain ⟨q,r⟩ := forward hm hn hp
  exact ⟨q,k,(r _).mp d,fun g => nd ((r _).mpr g)⟩

theorem sampled (h : Admissible P C) (m n : ℕ) (hn : 1 < n) (l : 13 ≤ m*n) :
    ∃ p, OddAt (V P C m) (-(-C)^m) p n := by
  obtain ⟨p,q⟩ := Unrestricted.target P C h _ l
  exact ⟨p,odd_forward (Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at l;omega)) hn q⟩

theorem triple (h : Admissible P C) (n : ℕ) (hn : 5 ≤ n) :
    ∃ p, OddAt (P*(P^2+3*C)) (C^3) p n := by
  have e : V P C 3 = P*(P^2+3*C) := by simp [V];ring
  have f := sampled h 3 n (by omega) (by omega)
  rwa [e,show -(-C)^3 = C^3 by ring] at f

theorem long_stride (h : Admissible P C) (m : ℕ) (hm : 7 ≤ m)
    (n : ℕ) (hn : 2 ≤ n) : ∃ p, OddAt (V P C m) (-(-C)^m) p n :=
  sampled h m n hn (by nlinarith)

open Finset

theorem product_obstruction {s : Finset ℕ} (hn : n ∈ s) (pos : ∀ i ∈ s, 0 < i)
    (top : ∀ i ∈ s, i ≤ n) (f : OddAt P C p n) :
    ¬ IsSquare (∏ i ∈ s, (U P C i).natAbs) := by
  obtain ⟨⟨hp,_,_,old⟩,k,d,nd⟩ := f
  have nz : U P C n ≠ 0 := by intro a;apply nd;rw [a];exact dvd_zero _
  have odd := (exact_odd hp nz).mp ⟨k,d,nd⟩
  have a (i : ℕ) (hi : i ∈ s.erase n) : ¬ p ∣ (U P C i).natAbs := by
    obtain ⟨ine,ins⟩ := mem_erase.mp hi
    exact fun h => old i (pos i ins) (lt_of_le_of_ne (top i ins) ine) (Int.natCast_dvd.mpr h)
  have z (i : ℕ) (hi : i ∈ s) : (U P C i).natAbs ≠ 0 := by
    by_cases g : i = n
    · exact g.symm ▸ Int.natAbs_ne_zero.mpr nz
    · exact fun e => a i (mem_erase.mpr ⟨g,hi⟩) (by rw [e];exact dvd_zero _)
  intro sqr
  have ev : Even ((∏ i ∈ s, (U P C i).natAbs).factorization p) := by
    obtain ⟨r,hr⟩ := sqr
    rw [hr,← sq,Nat.factorization_pow,two_smul,Finsupp.add_apply]
    exact ⟨_,rfl⟩
  rw [Nat.factorization_prod_apply z,← sum_erase_add _ _ hn,
    sum_eq_zero (fun i hi => Nat.factorization_eq_zero_of_not_dvd (a i hi)),zero_add] at ev
  exact (Nat.not_even_iff_odd.mpr odd) ev

theorem square_iff (h : Admissible P C) (m : ℕ) (hm : 7 ≤ m)
    (s : Finset ℕ) (pos : ∀ i ∈ s, 0 < i) :
    IsSquare (∏ i ∈ s, (U (V P C m) (-(-C)^m) i).natAbs) ↔ s ⊆ {1} := by
  constructor
  · intro sqr i hi
    have hs : s.Nonempty := ⟨i,hi⟩
    by_contra bad
    rw [mem_singleton] at bad
    have u := le_max' s i hi
    have g := pos i hi
    obtain ⟨p,f⟩ := long_stride h m hm (s.max' hs) (by omega)
    exact product_obstruction (s.max'_mem hs) pos (fun j hj => le_max' s j hj) f sqr
  · intro a
    rw [prod_eq_one (fun i hi => by rw [mem_singleton.mp (a hi)];simp [U])]
    exact ⟨1,by simp⟩

theorem exact_transfer (hm : 0 < m) (hn : 1 < n) (hs : Supported m n) :
    OddAt P C p (m*n) ↔ OddAt (V P C m) (-(-C)^m) p n :=
  ⟨odd_forward hm hn,odd_transfer hm (by omega) hs⟩

end FirstPrimes.Stride
