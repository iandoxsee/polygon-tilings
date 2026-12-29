import DyadicUpper

/-! Odd-position masks at multiples of a prime, no rank assumptions. -/

namespace FirstPrimes.Dyadic
open Finset PrefixTranspose
variable {p D k n m : ℕ}

def bit (x : ZMod p) (j : ℕ) := middle p (x*j).val

def oddBit (x : ZMod p) (j : ℕ) := if j%2=1 then bit x j else 0

def odds (x : ZMod p) (n : ℕ) := ∑ j ∈ Ico 1 (n+1), oddBit x j

def raw (x : ZMod p) (n : ℕ) := ∑ j ∈ Ico 1 (n+1), bit x j

theorem bit_reflect [NeZero p] (x : ZMod p) (i j : ℕ) (hd : p ∣ i+j) : bit x i = bit x j := by
  have eq : (i : ZMod p) + j = 0 := by
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact hd
  unfold bit
  rw [eq_neg_of_add_eq_zero_left eq, mul_neg, middle_neg]

theorem odd_reflect [NeZero p] (x : ZMod p) (i j : ℕ) (h : i+j=2*p) :
    oddBit x i = oddBit x j := by
  have dv : p ∣ i+j := by rw [h]; exact dvd_mul_left _ _
  unfold oddBit
  rw [bit_reflect x i j dv]
  split_ifs <;> first | rfl | omega

theorem self (x : ZMod 2) : x+x=0 := by revert x; decide

/-- Reflection cancels a central interval of positions. Any fixed
position is required to have zero bit. -/
theorem central_zero (f : ℕ → ZMod 2) (M : ℕ)
    (hr : ∀ i j, i+j=M → f i = f j) (hz : ∀ i, 2*i=M → f i=0)
    {u v : ℕ} (e : u+v=M+1) : ∑ j ∈ Ico u v, f j = 0 := by
  apply sum_involution (fun j _ => M-j)
  · intro i hi
    rw [mem_Ico] at hi
    rw [← hr i (M-i) (by omega)]
    exact self _
  · intro i hi hne
    rw [mem_Ico] at hi
    intro bad
    exact hne (hz i (by omega))
  · intro i hi
    rw [mem_Ico] at hi ⊢
    omega
  · intro i hi
    rw [mem_Ico] at hi
    omega

theorem odds_shift [NeZero p] (x : ZMod p) (n : ℕ) :
    odds x (2*p+n) = odds x n := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne _)
  have hmid (i : ℕ) (h : 2*i=2*p) : oddBit x i = 0 := by
    rw [show i=p by omega]
    simp [oddBit,bit,middle]
  have hz := central_zero (oddBit x) (2*p) (odd_reflect x) hmid
    (u := 1) (v := 2*p) (by omega)
  have hz' : ∑ j ∈ Ico 1 (2*p+1), oddBit x j = 0 := by
    rw [← sum_Ico_consecutive _ (by omega : 1 ≤ 2*p) (by omega : 2*p ≤ 2*p+1), hz]
    simp [oddBit, show 2*p%2 = 0 by omega]
  unfold odds
  rw [← sum_Ico_consecutive _ (by omega : 1 ≤ 2*p+1) (by omega : 2*p+1 ≤ 2*p+n+1), hz',
      zero_add, show 2*p+1=1+2*p by omega, show 2*p+n+1=n+1+2*p by omega, ← sum_Ico_add]
  apply sum_congr rfl
  intro j _
  unfold oddBit bit
  simp [show (2*p+j)%2=j%2 by omega]

theorem odds_opposite [NeZero p] (x : ZMod p) (n m : ℕ) (hn : n+m+1=2*p) (h : n ≤ m) :
    odds x m = odds x n := by
  have hmid (i : ℕ) (he : 2*i=2*p) : oddBit x i = 0 := by
    rw [show i=p by omega]
    simp [oddBit,bit,middle]
  have hz := central_zero (oddBit x) (2*p) (odd_reflect x) hmid
    (u := n+1) (v := m+1) (by omega)
  unfold odds
  rw [← sum_Ico_consecutive _ (by omega : 1 ≤ n+1) (by omega : n+1 ≤ m+1), hz, add_zero]

theorem raw_opposite [NeZero p] (x : ZMod p) (ho : Odd p) (n m : ℕ)
    (hn : n+m+1=p) (h : n ≤ m) :
    raw x m = raw x n := by
  rw [Nat.odd_iff] at ho
  have hz := central_zero (bit x) p (fun i j hij => bit_reflect x i j (by rw [hij]))
    (fun i _ => by omega) (u := n+1) (v := m+1) (by omega)
  unfold raw
  rw [← sum_Ico_consecutive _ (by omega : 1 ≤ n+1) (by omega : n+1 ≤ m+1), hz, add_zero]

theorem odds_formula (x : ZMod p) (n : ℕ) :
    odds x n = raw x n + raw (2*x) (n/2) := by
  have even : (∑ j ∈ Ico 1 (n+1) with j%2=0, bit x j) = raw (2*x) (n/2) := by
    unfold raw
    symm
    apply sum_bij (fun j _ => 2*j)
    · intro j hj
      simp only [mem_filter,mem_Ico] at hj ⊢
      omega
    · intro i _ j _ h
      omega
    · intro j hj
      simp only [mem_filter,mem_Ico] at hj
      exact ⟨j/2, mem_Ico.mpr (by omega), by omega⟩
    · intro j _
      unfold bit
      simp only [Nat.cast_mul, Nat.cast_ofNat, mul_comm, mul_left_comm]
  rw [← even, sum_filter]
  unfold odds raw
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold oddBit
  split_ifs <;> first | omega | exact (self _).symm | rw [add_zero]

theorem odd_list (x : ZMod p) (n : ℕ) :
    odds x n = ∑ j ∈ range ((n+1)/2), bit x (2*j+1) := by
  unfold odds oddBit
  rw [← sum_filter]
  symm
  apply sum_bij (fun j _ => 2*j+1)
  · intro j hj
    simp only [mem_filter, mem_Ico, mem_range] at hj ⊢
    omega
  · intro i _ j _ h
    omega
  · intro j hj
    simp only [mem_filter, mem_Ico] at hj
    exact ⟨j/2, mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl

theorem bit_dyadic [NeZero p] [NeZero D] (cp : p.Coprime D) (hd : ¬3 ∣ D)
    (j : ℕ) (hj : 3*j < p) :
    bit ((D : ZMod p)⁻¹) j = pattern p D j := by
  apply transfer cp hd hj (ZMod.val_lt _)
  have e : (D : ZMod p) * ((((D : ZMod p)⁻¹ * j).val) : ZMod p) = j := by
    rw [ZMod.natCast_zmod_val, ← mul_assoc, ZMod.coe_mul_inv_eq_one _ cp.symm, one_mul]
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, Nat.ModEq,
      Nat.mod_eq_of_lt (show j < p by omega)] at e
  exact e

theorem pattern_two (hp : Odd p) (j : ℕ) :
    pattern p 2 (2*j+1) = 1 := by
  have e : (p : ZMod 2) = 1 := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast, Nat.odd_iff.mp hp]
    decide
  unfold pattern
  rw [e, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
  rw [inv_one, mul_one]
  decide

theorem odd_small [NeZero p] (hp : Odd p) (n : ℕ) (hn : 0 < n) (hl : 3*n < p) :
    ∃ i : ℕ, odds ((((2^i : ℕ) : ZMod p))⁻¹) n = 1 := by
  let L := (n+1)/2
  have cp := Nat.coprime_two_right.mpr hp
  have hj (j : ℕ) (h : j ∈ range L) : 3*(2*j+1) < p := by
    rw [mem_range] at h
    unfold L at h
    omega
  by_cases parity : L % 2 = 1
  · refine ⟨1, ?_⟩
    rw [pow_one, odd_list]
    change (∑ j ∈ range L, bit (((2 : ℕ) : ZMod p)⁻¹) (2*j+1)) = 1
    calc
      _ = ∑ _j ∈ range L, (1 : ZMod 2) := by
        apply sum_congr rfl
        intro j h
        rw [bit_dyadic cp (by decide) _ (hj j h), pattern_two hp]
      _ = 1 := by
        rw [sum_const, card_range, nsmul_eq_mul, mul_one]
        apply ZMod.val_injective
        rw [ZMod.val_natCast, parity]
        decide
  · obtain ⟨i,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (show L ≠ 0 by unfold L; omega)
    refine ⟨i+2, ?_⟩
    rw [odd_list]
    have hv : (L : ZMod 2) = 0 := by rw [ZMod.natCast_eq_zero_iff]; omega
    have hdiv : ¬3 ∣ 4*2^i := by
      rw [show 4*2^i = 2^(i+2) by rw [pow_add]; ring]
      exact no_three _
    have cp' : p.Coprime (4*2^i) := by
      rw [show 4*2^i = 2^(i+2) by rw [pow_add]; ring]
      exact cp.pow_right _
    have h := odd_blocks cp' (no_three i) m hm
    rw [← he, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, hv, zero_mul, add_zero] at h
    rw [← h, show 2^(i+2) = 4*2^i by rw [pow_add]; ring]
    apply sum_congr rfl
    intro j hmem
    exact bit_dyadic cp' hdiv _ (hj j hmem)

section Prime
variable [Fact p.Prime]

theorem odd_nonperiod (hp : 7 ≤ p) (k : ℕ) (hk : 0 < k) (hu : 3*k < p) :
    ∃ x : ZMod p, x ≠ 0 ∧ odds (2*x) k ≠ odds x k := by
  have h6 := prime_residue hp
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := by
    change (((2 : ℕ) : ZMod p)) ≠ 0
    exact ZMod.val_pos.mp (by rw [ZMod.val_natCast_of_lt (by omega : 2<p)]; decide)
  have hb : odds (1 : ZMod p) k = 0 := by
    unfold odds
    apply sum_eq_zero
    intro i hi
    rw [mem_Ico] at hi
    unfold oddBit bit
    rw [one_mul, ZMod.val_natCast_of_lt (by omega : i < p)]
    unfold middle
    split_ifs <;> first | omega | rfl
  obtain ⟨i,h⟩ := odd_small ho k hk hu
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  by_contra! bad
  have all (j : ℕ) : odds (((2 : ZMod p)^j)⁻¹) k = 0 := by
    induction j with
    | zero => simpa using hb
    | succ j ih =>
      rw [← bad _ (inv_ne_zero (pow_ne_zero _ h2)), pow_succ, mul_inv_rev,
          ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
      exact ih
  exact one_ne_zero (h.symm.trans (all i))

theorem double_nonperiod (hp : 7 ≤ p) :
    ∃ x : ZMod p, x ≠ 0 ∧ odds (2*x) (2*p/3) ≠ odds x (2*p/3) := by
  have h6 := prime_residue hp
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have h (x : ZMod p) : odds x (2*p/3) =
      raw x (p/3) + raw (2*x) (p/3) := by
    rw [odds_formula, raw_opposite x ho (p/3) (2*p/3) (by omega) (by omega)]
    rw [show 2*p/3/2 = p/3 by omega]
  obtain ⟨x,hx,hlt,hn⟩ := fourth_nonperiod_nat hp
  have nz : (x : ZMod p) ≠ 0 := ZMod.val_pos.mp (by rw [ZMod.val_natCast_of_lt hlt]; omega)
  refine ⟨x,nz,?_⟩
  rw [h,h,add_comm (raw (2*(x:ZMod p)) (p/3))]
  intro bad
  have eq := add_right_cancel bad
  rw [show 2*(2*(x:ZMod p)) = ((4*x : ℕ) : ZMod p) by push_cast; ring] at eq
  apply hn
  simpa only [raw, bit, ← Nat.cast_mul, ZMod.val_natCast] using eq

theorem fold_multiple (hp : 7 ≤ p) (x : ZMod p) (A : ℕ) (ha : ¬3 ∣ A) :
    odds x (p*A/3) = odds x (if A%2 = 1 then p/3 else 2*p/3) := by
  have h6 := prime_residue hp
  have shift (n i : ℕ) : odds x (2*p*i+n) = odds x n := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ, add_comm _ (2*p), add_assoc, odds_shift, ih]
  have red : odds x (p*A/3) = odds x (p*(A%6)/3) := by
    have eq : p*A/3 = 2*p*(A/6) + p*(A%6)/3 := by
      have aux : p*A = 3*(2*p*(A/6)) + p*(A%6) := by
        calc
          _ = p*(A % 6 + 6*(A/6)) := by rw [Nat.mod_add_div]
          _ = _ := by ring
      omega
    rw [eq]
    exact shift _ _
  rw [red]
  have casesA : A%6=1 ∨ A%6=2 ∨ A%6=4 ∨ A%6=5 := by omega
  rcases casesA with h|h|h|h <;> rw [h]
  · rw [if_pos (by omega),mul_one]
  · rw [if_neg (by omega),mul_comm p 2]
  · rw [if_neg (by omega)]
    exact odds_opposite x _ _ (by omega) (by omega)
  · rw [if_pos (by omega)]
    exact odds_opposite x _ _ (by omega) (by omega)

theorem multiple_nonperiod (hp : 7 ≤ p) (A : ℕ) (ha : ¬3 ∣ A) :
    ∃ x : ZMod p, x ≠ 0 ∧ odds (2*x) (p*A/3) ≠ odds x (p*A/3) := by
  simp_rw [fold_multiple hp _ A ha]
  split
  · have h6 := prime_residue hp
    exact odd_nonperiod hp _ (by omega) (by omega)
  · exact double_nonperiod hp

end Prime

/-- A strict cutoff c*j < M using odd positions prime to p. -/
def mask (p M c x : ℕ) : ZMod 2 :=
  ∑ j ∈ range M with 0<j ∧ c*j<M ∧ j%2=1 ∧ ¬p ∣ j, middle p (x*j % p)

theorem mask_eq (M c x : ℕ) (hc : c=3 ∨ c=6) (hM : ¬3 ∣ M) :
    mask p M c x = odds (x : ZMod p) (M/c) := by
  have h : (range M).filter (fun j => 0<j ∧ c*j<M ∧ j%2=1 ∧ ¬p ∣ j) =
      (Ico 1 (M/c+1)).filter (fun j => j%2=1 ∧ ¬p ∣ j) := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    rcases hc with rfl|rfl <;> omega
  unfold mask odds
  rw [h, sum_filter]
  apply sum_congr rfl
  intro j _
  unfold oddBit bit
  by_cases hd : p ∣ j
  · have hz : (j : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff j p).mpr hd
    simp [hd,hz,middle]
  · simp only [hd, not_false_eq_true, and_true, ← Nat.cast_mul, ZMod.val_natCast]

theorem mask_nonperiod [Fact p.Prime] (hp : 7 ≤ p) (M c A : ℕ)
    (hc : c=3 ∨ c=6) (he : 3*M = c*(p*A)) (ha : ¬3 ∣ A) (hM : ¬3 ∣ M) :
    ∃ x : ℕ, 0<x ∧ x<p ∧ mask p M c (2*x) ≠ mask p M c x := by
  obtain ⟨x,hx,h⟩ := multiple_nonperiod hp A ha
  refine ⟨x.val,ZMod.val_pos.mpr hx,x.val_lt,?_⟩
  have eq : M/c = p*A/3 := by rcases hc with rfl|rfl <;> omega
  rw [mask_eq _ _ _ hc hM,mask_eq _ _ _ hc hM,eq,Nat.cast_mul,Nat.cast_ofNat,
    ZMod.natCast_zmod_val]
  exact h

/-- Both odd-position tests work for every even multiple of p prime to 3,
with no restriction on the other prime factors of the multiple. -/
theorem even_mask_nonperiod [Fact p.Prime] (hp : 7 ≤ p) (B c : ℕ)
    (hc : c=3 ∨ c=6) (hB : ¬3 ∣ B) :
    ∃ x : ℕ, 0<x ∧ x<p ∧ mask p (2*p*B) c (2*x) ≠ mask p (2*p*B) c x := by
  have h6 := prime_residue hp
  have hM : ¬ 3 ∣ 2*p*B := by
    rw [Nat.prime_three.dvd_mul, Nat.prime_three.dvd_mul]
    omega
  rcases hc with rfl | rfl
  · apply mask_nonperiod hp _ _ (2*B) (Or.inl rfl) (by ring) _ hM
    rw [Nat.prime_three.dvd_mul]
    omega
  · exact mask_nonperiod hp _ _ B (Or.inr rfl) (by ring) hB hM

/-- The exact two families needed for the mixed prime-power descent. -/
theorem mixed_nonperiod (p a b c : ℕ) (prime : p.Prime) (hp : 7 ≤ p)
    (hc : c=3 ∨ c=6) :
    let M := 2^(b+1)*p^(a+1)
    ∃ x : ℕ, 0<x ∧ x<p ∧ mask p M c (2*x) ≠ mask p M c x := by
  letI : Fact p.Prime := ⟨prime⟩
  dsimp only
  rw [show 2^(b+1)*p^(a+1) = 2*p*(2^b*p^a) by rw [pow_succ,pow_succ]; ring]
  apply even_mask_nonperiod hp _ _ hc
  rw [Nat.prime_three.dvd_mul]
  have h6 := prime_residue hp
  exact not_or.mpr ⟨no_three b, fun h => (show ¬3 ∣ p by omega)
    (Nat.prime_three.dvd_of_dvd_pow h)⟩

end FirstPrimes.Dyadic
#print axioms FirstPrimes.Dyadic.odd_nonperiod
#print axioms FirstPrimes.Dyadic.double_nonperiod
#print axioms FirstPrimes.Dyadic.even_mask_nonperiod
#print axioms FirstPrimes.Dyadic.mixed_nonperiod
