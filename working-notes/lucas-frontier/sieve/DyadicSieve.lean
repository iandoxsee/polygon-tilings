import Mathlib.FieldTheory.Finite.Basic
import DyadicMasks

/-! Persistence under sieving by additional primes having a power equal
to ±2 modulo p, when doubling has odd order modulo sign. -/

namespace FirstPrimes.Dyadic
open Finset
variable {p : ℕ}

def Detects (f : ZMod p → ZMod 2) : Prop :=
  ∃ x, x ≠ 0 ∧ f (2*x) ≠ f x

def shiftSum (q : ZMod p) (f : ZMod p → ZMod 2) (x : ZMod p) :=
  f x + f (q*x)

def OddOrbit (p : ℕ) : Prop :=
  ∃ n : ℕ, Odd n ∧ ((2 : ZMod p)^n = 1 ∨ (2 : ZMod p)^n = -1)

def Covers (p : ℕ) (q : ZMod p) : Prop :=
  ∃ n : ℕ, q^n = 2 ∨ q^n = -2

theorem iterate {f : ZMod p → ZMod 2} {q : ZMod p}
    (h : ∀ x, f (q*x) = f x) (i : ℕ) (x : ZMod p) : f (q^i*x) = f x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',mul_assoc,h,ih]

/-- A lost signal would force a period of four. An odd orbit of doubling
then forces a period of two. -/
theorem shift_detects (ho : OddOrbit p) {q : ZMod p} (hq : Covers p q)
    {f : ZMod p → ZMod 2} (hs : ∀ x, f (-x) = f x) (hd : Detects f) :
    Detects (shiftSum q f) := by
  unfold Detects at *
  by_contra! bad
  let g := shiftSum 2 f
  have per (x : ZMod p) : g (q*x) = g x := by
    by_cases z : x=0
    · simp [z]
    have e := bad x z
    unfold shiftSum at e
    unfold g shiftSum
    rw [mul_left_comm, add_comm (f x)]
    rw [add_comm (f (q*x))]
    exact (show ∀ a b c d : ZMod 2, a+b=c+d → b+d=a+c by decide)
      _ _ _ _ e
  have two (x : ZMod p) : g (2*x) = g x := by
    obtain ⟨n,en⟩ := hq
    have e := iterate per n x
    rcases en with h|h
    · rwa [h] at e
    · unfold g shiftSum at *
      rwa [h,neg_mul,hs,mul_neg,hs] at e
  have four (x : ZMod p) : f ((2:ZMod p)^2*x) = f x := by
    have e := two x
    unfold g shiftSum at e
    rw [add_comm (f x)] at e
    rw [pow_two,mul_assoc]
    exact add_left_cancel e
  obtain ⟨x,_,hne⟩ := hd
  obtain ⟨n,⟨k,rfl⟩,e⟩ := ho
  have h := iterate four k (2*x)
  rw [← mul_assoc,← pow_mul,← pow_succ] at h
  apply hne
  rcases e with e|e <;> simpa only [e,neg_mul,one_mul,hs] using h.symm

def place (p c M : ℕ) (L : List ℕ) (j : ℕ) : Prop :=
  0 < j ∧ c*j<M ∧ j%2=1 ∧ ¬p ∣ j ∧ ∀ q∈L, ¬ q ∣ j

instance place_dec (p c M : ℕ) (L : List ℕ) (j : ℕ) : Decidable (place p c M L j) := by
  unfold place
  infer_instance

def screened (p c M : ℕ) (L : List ℕ) (x : ZMod p) :=
  ∑ j ∈ range M with place p c M L j, bit x j

theorem screen_sym [NeZero p] (c M : ℕ) (L : List ℕ) (x : ZMod p) :
    screened p c M L (-x) = screened p c M L x := by
  unfold screened
  apply sum_congr rfl
  intro j _
  unfold bit
  rw [neg_mul,middle_neg]

theorem screen_step (M c q : ℕ) (L : List ℕ) (hq : 0<q) (hodd : Odd q)
    (cp : p.Coprime q) (cl : ∀ r∈L, q.Coprime r) (x : ZMod p) :
    screened p c (q*M) (q::L) x =
      screened p c (q*M) L x + screened p c M L ((q:ZMod p)*x) := by
  let S := (range (q*M)).filter (place p c (q*M) L)
  have mult (j : ℕ) : place p c (q*M) L (q*j) ↔ place p c M L j := by
    have aux (r : ℕ) (h : r.Coprime q) : r ∣ q*j ↔ r ∣ j :=
      ⟨h.dvd_of_dvd_mul_left, (dvd_mul_of_dvd_right · q)⟩
    have divs : (∀ r∈L, ¬r∣q*j) ↔ (∀ r∈L, ¬r∣j) := by
      constructor <;> intro h r hr <;> specialize h r hr
      · rwa [aux _ (cl _ hr).symm] at h
      · rwa [aux _ (cl _ hr).symm]
    unfold place
    rw [mul_pos_iff_of_pos_left hq, mul_left_comm c, mul_lt_mul_iff_right₀ hq,
        ← Nat.odd_iff, ← Nat.odd_iff, Nat.odd_mul, and_iff_right hodd, aux p cp, divs]
  have eql : S.filter (fun j => ¬q ∣ j) = (range (q*M)).filter (place p c (q*M) (q::L)) := by
    ext j
    simp only [S,mem_filter,place,List.forall_mem_cons]
    tauto
  have eq : screened p c M L ((q:ZMod p)*x) = ∑ j ∈ S with q ∣ j, bit x j := by
    unfold screened
    apply sum_bij (fun j _ => q*j)
    · intro j hj
      simp only [S,mem_filter,mem_range,mult,mul_lt_mul_iff_right₀ hq] at *
      exact ⟨hj,dvd_mul_right _ _⟩
    · exact fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hq h
    · intro j hj
      rw [mem_filter] at hj
      obtain ⟨i,rfl⟩ := hj.2
      have hh := hj.1
      simp only [S,mem_filter,mem_range,mult,mul_lt_mul_iff_right₀ hq] at hh
      exact ⟨i, by rw [mem_filter,mem_range]; exact hh, rfl⟩
    · intro j _
      unfold bit
      rw [Nat.cast_mul, mul_comm (q:ZMod p) x, mul_assoc]
  rw [eq]
  have h := sum_filter_add_sum_filter_not S (fun j => q∣j) (bit x)
  rw [eql] at h
  unfold screened
  change _ = (∑ j ∈ S, bit x j) + _
  rw [← h,add_comm,← add_assoc,self,zero_add]


/-- Extra signed translations, also useful for norm factors. -/
def passes (L : List (ZMod p)) (f : ZMod p → ZMod 2) : ZMod p → ZMod 2 :=
  match L with
  | [] => f
  | q::qs => shiftSum q (passes qs f)

theorem passes_sym {f : ZMod p → ZMod 2} (hs : ∀ x, f (-x) = f x)
    (L : List (ZMod p)) (x : ZMod p) : passes L f (-x) = passes L f x := by
  induction L generalizing x with
  | nil => exact hs x
  | cons q qs ih => simp only [passes,shiftSum,mul_neg,ih]

theorem passes_detect (ho : OddOrbit p) {f : ZMod p → ZMod 2}
    (hs : ∀ x, f (-x) = f x) (hd : Detects f)
    (L : List (ZMod p)) (hc : ∀ q∈L, Covers p q) : Detects (passes L f) := by
  induction L with
  | nil => exact hd
  | cons q qs ih =>
    rw [List.forall_mem_cons] at hc
    exact shift_detects ho hc.1 (passes_sym hs _) (ih hc.2)

section Prime
variable [Fact p.Prime]

def base (p c B : ℕ) (x : ZMod p) : ZMod 2 :=
  odds x (if c=6 ∧ B%2=1 then p/3 else 2*p/3)

theorem no_filters (hp : 7 ≤ p) (c B : ℕ) (hc : c=3 ∨ c=6) (hB : ¬3 ∣ B)
    (x : ZMod p) : screened p c (2*p*B) [] x = base p c B x := by
  have h6 := prime_residue hp
  have hM : ¬ 3 ∣ 2*p*B := by
    rw [Nat.prime_three.dvd_mul, Nat.prime_three.dvd_mul]
    omega
  have he : screened p c (2*p*B) [] x = mask p (2*p*B) c x.val := by
    simp only [screened,place,show (∀ j : ℕ, (∀ q∈([] : List ℕ), ¬q ∣ j) ↔ True) by simp,and_true,mask,bit,
      ← ZMod.val_natCast (n := p), Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [he,mask_eq _ _ _ hc hM,ZMod.natCast_zmod_val]
  unfold base
  rcases hc with rfl|rfl
  · have h2 : ¬3 ∣ 2*B := by omega
    rw [show 2*p*B=p*(2*B) by ring,fold_multiple hp _ (2*B) h2]
    simp
  · rw [show 2*p*B/6=p*B/3 by rw [mul_assoc]; omega,fold_multiple hp _ _ hB]
    simp

/-- Each additional exclusion of multiples of q changes the folded count
by one additive translate. The same cutoff works on both sides since q is odd. -/
theorem screen_product (hp : 7 ≤ p) (c B : ℕ) (hc : c=3 ∨ c=6) (hB : ¬3 ∣ B)
    (L : List ℕ) (hl : ∀ q∈L, q∣B ∧ Odd q ∧ p.Coprime q)
    (pair : L.Pairwise Nat.Coprime) :
    screened p c (2*p*B) L = passes (L.map Nat.cast) (base p c B) := by
  induction L generalizing B with
  | nil => exact funext (no_filters hp c B hc hB)
  | cons q qs ih =>
    rw [List.pairwise_cons] at pair
    rw [List.forall_mem_cons] at hl
    obtain ⟨⟨⟨C,rfl⟩,oddq,cp⟩,rest⟩ := hl
    have hC : ¬3 ∣ C := fun h => hB (dvd_mul_of_dvd_right h _)
    have lower (r : ℕ) (hr : r ∈ qs) : r∣C ∧ Odd r ∧ p.Coprime r :=
      ⟨(pair.1 _ hr).symm.dvd_of_dvd_mul_left (rest r hr).1,(rest r hr).2⟩
    have eq : base p c (q*C) = base p c C := by
      unfold base
      simp only [← Nat.odd_iff, Nat.odd_mul, and_iff_right oddq]
    have pos : 0<q := by rw [Nat.odd_iff] at oddq; omega
    funext x
    rw [mul_left_comm,screen_step _ _ _ _ pos oddq cp pair.1,mul_left_comm q,
        ih _ hB rest pair.2, ih _ hC lower pair.2,eq]
    rfl

theorem screened_detects (hp : 7 ≤ p) (ho : OddOrbit p)
    (c B : ℕ) (hc : c=3 ∨ c=6) (hB : ¬3 ∣ B)
    (L : List ℕ) (hl : ∀ q∈L, q∣B ∧ Odd q ∧ p.Coprime q)
    (pair : L.Pairwise Nat.Coprime) (cov : ∀ q∈L, Covers p q) :
    Detects (screened p c (2*p*B) L) := by
  rw [screen_product hp c B hc hB L hl pair]
  apply passes_detect ho
  · intro x
    rw [← no_filters hp _ _ hc hB,← no_filters hp _ _ hc hB]
    exact screen_sym _ _ _ _
  · unfold base
    by_cases h : c=6 ∧ B%2=1
    · simp only [if_pos h]
      have := prime_residue hp
      exact odd_nonperiod hp _ (by omega) (by omega)
    · simp only [if_neg h]
      exact double_nonperiod hp
  · intro q h
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h
    exact cov n hn

theorem odd_orbit_of_three (hp : 7 ≤ p) (h3 : p%4=3) : OddOrbit p := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    change (((2 : ℕ) : ZMod p)) ≠ 0
    exact ZMod.val_pos.mp (by rw [ZMod.val_natCast_of_lt (by omega : 2<p)]; decide)
  refine ⟨(p-1)/2, Nat.odd_iff.mpr (by omega), sq_eq_one_iff.mp ?_⟩
  rw [← pow_mul, show (p-1)/2*2=p-1 by omega, ZMod.pow_card_sub_one_eq_one h2]

theorem covers_inv {q : ZMod p} (nz : q ≠ 0) (h : Covers p q) : Covers p q⁻¹ := by
  have pp : p.Prime := Fact.out
  have pv := pp.two_le
  have hq : q⁻¹ ^ (p-2) = q := by
    apply (mul_left_inj' (inv_ne_zero nz)).mp
    rw [← pow_succ,show p-2+1=p-1 by omega,ZMod.pow_card_sub_one_eq_one (inv_ne_zero nz),
       mul_inv_cancel₀ nz]
  obtain ⟨n,h⟩ := h
  exact ⟨(p-2)*n,by rw [pow_mul,hq]; exact h⟩

noncomputable def extra (p B : ℕ) :=
  (B.primeFactors.filter fun r => r≠2 ∧ r≠p).toList

omit [Fact p.Prime] in
theorem extra_iff (B q : ℕ) :
    q ∈ extra p B ↔ (q.Prime ∧ q∣B ∧ B≠0) ∧ q≠2 ∧ q≠p := by
  rw [extra,mem_toList,mem_filter,Nat.mem_primeFactors]

theorem exact_filter (c B j : ℕ) (hB : ¬3 ∣ B) :
    place p c (2*p*B) (extra p B) j ↔
      0<j ∧ c*j<2*p*B ∧ (2*p*B).Coprime j := by
  have pp : p.Prime := Fact.out
  unfold place
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left,
      Nat.coprime_two_left,pp.coprime_iff_not_dvd,Nat.odd_iff]
  constructor
  · rintro ⟨a,b,o,npj,rest⟩
    refine ⟨a,b,⟨o,npj⟩,Nat.coprime_of_dvd ?_⟩
    intro q hq hd
    by_cases ht : q=2
    · rw [ht]; omega
    by_cases he : q=p
    · exact he.symm ▸ npj
    exact rest q ((extra_iff _ _).mpr ⟨⟨hq,hd,by omega⟩,ht,he⟩)
  · rintro ⟨a,b,⟨o,npj⟩,cop⟩
    refine ⟨a,b,o,npj,?_⟩
    intro q hq
    have qq := ((extra_iff _ _).mp hq).1
    exact qq.1.coprime_iff_not_dvd.mp (cop.of_dvd_left qq.2.1)

def unitsOnly (p c M : ℕ) (x : ZMod p) : ZMod 2 :=
  ∑ j ∈ range M with 0<j ∧ c*j<M ∧ M.Coprime j, bit x j

/-- A unit-filtered mask survives any further sequence of covered factors. -/
theorem unit_detects (hp : 7 ≤ p) (ho : OddOrbit p)
    (c B : ℕ) (hc : c=3 ∨ c=6) (hB : ¬3 ∣ B)
    (cov : ∀ q : ℕ, q.Prime → q∣B → q≠2 → q≠p → Covers p q)
    (L : List (ZMod p)) (cl : ∀ r∈L, Covers p r) :
    Detects (passes L (unitsOnly p c (2*p*B))) := by
  have eq : unitsOnly p c (2*p*B) = screened p c (2*p*B) (extra p B) := by
    funext x
    unfold unitsOnly screened
    apply sum_congr _ fun _ _ => rfl
    ext j
    rw [mem_filter,mem_filter,exact_filter _ _ _ hB]
  rw [eq]
  apply passes_detect ho (screen_sym _ _ _) _ L cl
  apply screened_detects hp ho c B hc hB
  · intro q h
    obtain ⟨⟨hq,hd,_⟩,ht,ne⟩ := (extra_iff _ _).mp h
    exact ⟨hd,hq.odd_of_ne_two ht,(Nat.coprime_primes Fact.out hq).mpr ne.symm⟩
  · apply (Finset.nodup_toList _).pairwise_of_forall_ne
    intro i hi j hj ne
    exact (Nat.coprime_primes ((extra_iff _ _).mp hi).1.1
      ((extra_iff _ _).mp hj).1.1).mpr ne
  · intro q h
    obtain ⟨⟨hq,hd,_⟩,ht,ne⟩ := (extra_iff _ _).mp h
    exact cov q hq hd ht ne

theorem unit_nonperiod (hp : 7 ≤ p) (ho : OddOrbit p)
    (c B : ℕ) (hc : c=3 ∨ c=6) (hB : ¬3 ∣ B)
    (cov : ∀ q : ℕ, q.Prime → q∣B → q≠2 → q≠p → Covers p q) :
    let M := 2*p*B
    ∃ x : ℕ, 0<x ∧ x<p ∧
      (∑ j ∈ range M with 0<j ∧ c*j<M ∧ M.Coprime j,
         PrefixTranspose.middle p (2*x*j % p)) ≠
      ∑ j ∈ range M with 0<j ∧ c*j<M ∧ M.Coprime j,
         PrefixTranspose.middle p (x*j % p) := by
  obtain ⟨z,hz,h⟩ := unit_detects hp ho c B hc hB cov [] (by simp)
  refine ⟨z.val,ZMod.val_pos.mpr hz,z.val_lt,?_⟩
  simpa only [passes,unitsOnly, bit,← ZMod.val_natCast (n := p),Nat.cast_mul,
    Nat.cast_ofNat,ZMod.natCast_zmod_val] using h
end Prime

end FirstPrimes.Dyadic
#print axioms FirstPrimes.Dyadic.shift_detects
#print axioms FirstPrimes.Dyadic.screen_product
#print axioms FirstPrimes.Dyadic.odd_orbit_of_three
#print axioms FirstPrimes.Dyadic.exact_filter
#print axioms FirstPrimes.Dyadic.unit_detects
#print axioms FirstPrimes.Dyadic.unit_nonperiod
#print axioms FirstPrimes.Dyadic.covers_inv
