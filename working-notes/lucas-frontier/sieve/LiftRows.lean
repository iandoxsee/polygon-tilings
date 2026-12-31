import OddRaw

/-! Collecting individual dyadic rows into a single pair of rational
functions, as in §§3–4 of split-four.md. The starting point is (5)
after extracting the two binomial coefficients as geometric fractions.
The bit at exponent zero has the same correction in both fractions.
These corrections cancel in characteristic two.

Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.LiftRows
open Finset
variable {K : Type*} [Field K] [CharP K 2] {M D N a e l k : ℕ}
    {double delta : Bool} {x : K}

/-- For allowed lifts and monomial exponents, 0 ≤ l,u < e.
The extra two periods make the natural-number subtraction exact. -/
def slot (e l u : ℕ) : ℕ := (2*e + e/2 - l - u) % e

def atom (e k : ℕ) (x : K) : K := x^k / (1+x^e)

/-- double = true for 2∥q. Otherwise delta selects u=0 or e/2. -/
def row (e l : ℕ) (double delta : Bool) (x : K) : K :=
  if double then
    atom e (slot e l (e/4)) x + atom e (slot e l (3*(e/4))) x
  else atom e (slot e l (if delta then e/2 else 0)) x

def allowed (a e : ℕ) (double : Bool) (l : ℕ) : Prop :=
  if a = 0 then l = 0 else if a = 1 then l = 2 else
    Odd l ∧ l < (if double then e/2 else e)

noncomputable def test (M D j : ℕ) (H : K → K) : K :=
  ∑ t ∈ primitiveRoots M K, t^(D*j) * (H t + H (t^2))

def Flat (M D N : ℕ) (H : K → K) : Prop :=
  ∀ j : ℕ, j.Coprime N → test M D j H = test M D 1 H

/-- Individual trace equalities. Neither the value nor the chosen lift
has to be common to different rows. -/
def Rows (K : Type*) [Field K] (M D N a : ℕ) (double delta : Bool) : Prop :=
  let e := max 4 (2^a)
  ∀ l, allowed a e double l → Flat M D N (row e l double delta : K → K)

omit [CharP K 2] in
theorem test_sum (M D j r : ℕ) (H : ℕ → K → K) :
    test M D j (fun t => ∑ i ∈ range r, H i t) = ∑ i ∈ range r, test M D j (H i) := by
  simp only [test,← sum_add_distrib,mul_sum]
  rw [sum_comm]

omit [CharP K 2] in
theorem flat_sum (r : ℕ) (H : ℕ → K → K) (flat : ∀ i < r, Flat M D N (H i)) :
    Flat M D N (fun t => ∑ i ∈ range r, H i t) := by
  intro j hj
  rw [test_sum,test_sum]
  exact sum_congr rfl fun i hi => flat i (mem_range.mp hi) j hj

omit [CharP K 2] in
theorem flat_eq {H F : K → K} (flat : Flat M D N H) (om : Odd M)
    (eq : ∀ t, IsPrimitiveRoot t M → H t = F t) : Flat M D N F := by
  have same (j : ℕ) : test M D j F = test M D j H := by
    apply sum_congr rfl
    intro t ht
    have prim := isPrimitiveRoot_of_mem_primitiveRoots ht
    rw [eq t prim,eq _ (prim.pow_of_coprime _ (Nat.coprime_two_left.mpr om))]
  intro j hj
  rw [same,same,flat j hj]

def f (x : K) := x/(1+x)
def F (x : K) := x/(1+x^2)

omit [CharP K 2] in
theorem to_raw {H : K → K} (flat : Flat M D N H)
    {s u b : ℕ} (hs : s = 2^u) (hb : b = 2 ∨ b = 4)
    (eq : ∀ t, IsPrimitiveRoot t M →
      H t + H (t^2) = f (t^s) + f (t^(s*b))) : OddRaw.Raw K M D N := by
  refine ⟨s,u,b,hs,hb,test M D 1 H,?_⟩
  intro j hj
  refine Eq.trans ?_ (flat j hj)
  apply sum_congr rfl
  intro t ht
  rw [eq t (isPrimitiveRoot_of_mem_primitiveRoots ht)]
  rfl

/-- In characteristic two the two rational maps differ by doubling. -/
theorem F_eq (h : 1+x ≠ 0) : F x = f x + f (x^2) := by
  have h2 : 1+x^2 = (1+x)^2 := by rw [CharTwo.add_sq,one_pow]
  simp only [F,f,h2]
  rw [pow_two (1+x), ← mul_div_mul_right x (1+x) h, ← add_div, mul_add x 1 x, mul_one,
    ← pow_two x,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem flat_F (om : Odd M) (hm : 1 < M) {s u : ℕ} (power : s = 2^u)
    (flat : Flat M D N (fun t : K => F (t^s))) :
    OddRaw.Raw K M D N := by
  apply to_raw flat power (b:=4) (Or.inr rfl)
  intro t ht
  have h := LargeTwo.denom_ne ht hm (power.symm ▸ (Nat.coprime_two_right.mpr om).pow_right u :
    M.Coprime s)
  have h' : 1 + (t^s)^2 ≠ 0 := by
    rw [← pow_mul]
    exact LargeTwo.denom_ne ht hm
      (Nat.coprime_mul_iff_right.mpr ⟨power.symm ▸ (Nat.coprime_two_right.mpr om).pow_right u,
        Nat.coprime_two_right.mpr om⟩)
  rw [← pow_mul t 2 s,pow_mul' t 2 s,F_eq h,F_eq h', add_assoc,
    ← add_assoc (f ((t^s)^2)),CharTwo.add_self_eq_zero,zero_add,← pow_mul (t^s),pow_mul t s 4]

/-- Single row at exponent zero. -/
theorem flat_zero (om : Odd M) (hm : 1 < M) {s u : ℕ} (power : s = 2^u)
    (flat : Flat M D N (atom s 0 : K → K)) :
    OddRaw.Raw K M D N := by
  apply to_raw flat power (b:=2) (Or.inl rfl)
  intro t ht
  have id (y : K) (hy : IsPrimitiveRoot y M) : atom s 0 y = 1+f (y^s) := by
    have cop : M.Coprime s := power.symm ▸ (Nat.coprime_two_right.mpr om).pow_right u
    have den := LargeTwo.denom_ne hy hm cop
    rw [atom,pow_zero,f,add_div' _ _ _ den, one_mul,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw [id t ht,id _ (ht.pow_of_coprime _ (Nat.coprime_two_left.mpr om)),add_add_add_comm,
    CharTwo.add_self_eq_zero,zero_add,← pow_mul,mul_comm 2 s]

/-- Summing all odd exponents at a common even denominator. -/
theorem odd_sum {r : ℕ} (den : 1+x^(2*r) ≠ 0) (h : 1+x^2 ≠ 0) :
    ∑ i ∈ range r, atom (2*r) (2*i+1) x = F x := by
  have gs := geom_sum_mul (x^2) r
  rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_comm _ (1 : K),
    add_comm _ (1 : K),← pow_mul] at gs
  have num : (∑ i ∈ range r, x^(2*i+1)) = (∑ i ∈ range r, (x^2)^i) * x := by
    simp only [sum_mul, pow_succ,pow_mul]
  unfold atom F
  simp only [div_eq_mul_inv,← sum_mul,num]
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_eq_div_iff den h]
  rw [mul_right_comm,gs,mul_comm]

theorem odd_rows (om : Odd M) (hm : 1 < M) {r u : ℕ} (power : 2*r = 2^u)
    (flat : ∀ i < r, Flat M D N (atom (2*r) (2*i+1) : K → K)) :
    OddRaw.Raw K M D N := by
  have all := flat_sum r (fun i => (atom (2*r) (2*i+1) : K → K)) flat
  apply flat_F om hm (s:=1) (u:=0) rfl
  apply flat_eq all om
  intro t ht
  rw [pow_one]
  exact odd_sum (LargeTwo.denom_ne ht hm
    (power.symm ▸ (Nat.coprime_two_right.mpr om).pow_right u))
    (LargeTwo.denom_ne ht hm (Nat.coprime_two_right.mpr om))

/-- A double row whose slots differ by E combines to one row at E. -/
theorem fold (om : Odd M) (hm : 1 < M) (cop : M.Coprime e)
    (flat : Flat M D N (fun t : K => atom (2*e) k t + atom (2*e) (k+e) t)) :
    Flat M D N (atom e k : K → K) := by
  apply flat_eq flat om
  intro t ht
  unfold atom
  rw [← add_div,LargeTwo.combine ht hm cop]

/-- Witness for the selected lift producing slot k. -/
theorem slot_of {u b : ℕ} (hk : k < e)
    (eq : 2*e + e/2 - l - u = k+b*e) : slot e l u = k := by
  rw [slot,eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hk]

/-- All odd slots occur for a single monomial c, including c = S^(e/2). -/
theorem single_slots (he : 4 ∣ e) (delta : Bool)
    (hk : k < e) (ok : Odd k) :
    ∃ l, Odd l ∧ l < e ∧ slot e l (if delta then e/2 else 0) = k := by
  obtain ⟨d,rfl⟩ := he
  rw [Nat.odd_iff] at ok
  cases delta
  · by_cases low : k < 2*d
    · refine ⟨2*d-k,Nat.odd_iff.mpr (by omega),by omega,?_⟩
      exact slot_of hk (b:=2) (by simp; omega)
    · refine ⟨6*d-k,Nat.odd_iff.mpr (by omega),by omega,?_⟩
      exact slot_of hk (b:=1) (by simp; omega)
  · refine ⟨4*d-k,Nat.odd_iff.mpr (by omega),by omega,?_⟩
    exact slot_of hk (b:=1) (by simp; omega)

/-- For two monomials a half-list covers both halves of the odd slots. -/
theorem double_slots (he : 4 ∣ e) (hk : k < e) (ok : Odd k) :
    ∃ l, Odd l ∧ l < e ∧
      ((slot (2*e) l (2*e/4) = k ∧ slot (2*e) l (3*(2*e/4)) = k+e) ∨
       (slot (2*e) l (2*e/4) = k+e ∧ slot (2*e) l (3*(2*e/4)) = k)) := by
  obtain ⟨d,rfl⟩ := he
  rw [Nat.odd_iff] at ok
  by_cases low : k < 2*d
  · refine ⟨2*d-k,Nat.odd_iff.mpr (by omega),by omega,Or.inl ⟨?_,?_⟩⟩
    · exact slot_of (by omega) (b:=2) (by omega)
    · exact slot_of (by omega) (b:=1) (by omega)
  · refine ⟨6*d-k,Nat.odd_iff.mpr (by omega),by omega,Or.inr ⟨?_,?_⟩⟩
    · exact slot_of (by omega) (b:=1) (by omega)
    · exact slot_of (by omega) (b:=1) (by omega)

/-- The odd-q branch, a ≥ 2. -/
theorem single_large (om : Odd M) (hm : 1 < M) (he : 4 ∣ e) (power : e = 2^a)
    (flat : ∀ l, Odd l → l < e → Flat M D N (row e l false delta : K → K)) :
    OddRaw.Raw K M D N := by
  have even : 2 ∣ e := dvd_trans (by decide : 2 ∣ 4) he
  have half := Nat.mul_div_cancel' even
  apply odd_rows om hm (half.trans power)
  intro i hi
  obtain ⟨l,ol,lt,eq⟩ := single_slots he delta (k:=2*i+1) (by omega) ⟨i,rfl⟩
  rw [half,← eq]
  exact flat l ol lt

/-- Reduce a half-list of double rows to individual atoms.
This also yields the unsummed equations used in §6. -/
theorem half_rows (om : Odd M) (hm : 1 < M) (he : 4 ∣ e) (cop : M.Coprime e)
    (flat : ∀ l, Odd l → l < e → Flat M D N (row (2*e) l true delta : K → K))
    (ok : Odd k) (hk : k < e) : Flat M D N (atom e k : K → K) := by
  obtain ⟨l,ol,lt,eq⟩ := double_slots he hk ok
  have pair := flat l ol lt
  unfold row at pair
  apply fold om hm cop
  rcases eq with ⟨a,b⟩ | ⟨a,b⟩
  · simpa only [row, if_true, a, b] using pair
  · simpa only [row, if_true, a, b,add_comm (atom _ (k+e) _)] using pair

/-- The even-q branch, a ≥ 3. Here e denotes half the original period. -/
theorem double_large (om : Odd M) (hm : 1 < M) (he : 4 ∣ e) (power : e = 2^a)
    (flat : ∀ l, Odd l → l < e → Flat M D N (row (2*e) l true delta : K → K)) :
    OddRaw.Raw K M D N := by
  have even : 2 ∣ e := dvd_trans (by decide : 2 ∣ 4) he
  have half := Nat.mul_div_cancel' even
  apply odd_rows om hm (half.trans power)
  intro i hi
  rw [half]
  exact half_rows om hm he (power.symm ▸ (Nat.coprime_two_right.mpr om).pow_right a) flat
    ⟨i,rfl⟩ (by omega)

/-- Odd q, a = 0 or 1. -/
theorem single_small (om : Odd M) (hm : 1 < M) (hl : l = 0 ∨ l = 2)
    (flat : Flat M D N (row 4 l false delta : K → K)) :
    OddRaw.Raw K M D N := by
  let k := slot 4 l (if delta then 2 else 0)
  have eq : k = 0 ∨ k = 2 := by
    unfold k
    rcases hl with rfl|rfl <;> cases delta <;> decide
  change Flat M D N (atom 4 k : K → K) at flat
  rcases eq with eq|eq <;> rw [eq] at flat
  · exact flat_zero om hm (u:=2) rfl flat
  · apply flat_F om hm (s:=2) (u:=1) rfl
    apply flat_eq flat om
    intro t _
    change t^2/(1+t^4) = t^2/(1+(t^2)^2)
    rw [← pow_mul]

/-- Even q, a = 0 or 1. -/
theorem double_small (om : Odd M) (hm : 1 < M) (hl : l = 0 ∨ l = 2)
    (flat : Flat M D N (row 4 l true delta : K → K)) :
    OddRaw.Raw K M D N := by
  have pair : Flat M D N (fun t : K => atom 4 1 t + atom 4 3 t) := by
    rcases hl with rfl|rfl
    · exact flat
    · change Flat M D N (fun t : K => atom 4 3 t + atom 4 1 t) at flat
      simpa only [add_comm (atom 4 3 _)] using flat
  have one := fold om hm (Nat.coprime_two_right.mpr om) (k:=1) pair
  exact odd_rows om hm (r:=1) (u:=1) rfl (by
    intro i hi
    rw [show i = 0 by omega]
    exact one)

/-- Even q, a = 2. -/
theorem double_mid (om : Odd M) (hm : 1 < M)
    (flat : Flat M D N (row 4 1 true delta : K → K)) :
    OddRaw.Raw K M D N := by
  have one := fold om hm (Nat.coprime_two_right.mpr om) (k:=0) flat
  exact flat_zero om hm (u:=1) rfl one

/-- All four rows of §4 give the same form of trace equation. No bound on
the exponent a, the odd level M or the number of its prime divisors. -/
theorem raw (om : Odd M) (hm : 1 < M) (rows : Rows K M D N a double delta) :
    OddRaw.Raw K M D N := by
  by_cases early : a ≤ 1
  · have at_l : Flat M D N (row 4 (2*a) double delta : K → K) := by
      rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl
      · exact rows 0 (by unfold allowed; simp)
      · exact rows 2 (by unfold allowed; simp)
    have cases : 2*a = 0 ∨ 2*a = 2 := by omega
    cases double
    · exact single_small om hm cases at_l
    · exact double_small om hm cases at_l
  have le : 2 ≤ a := by omega
  have le' : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) le
  unfold Rows at rows
  rw [max_eq_right le'] at rows
  have all : ∀ l, Odd l → l < (if double then 2^a/2 else 2^a) →
      Flat M D N (row (2^a) l double delta : K → K) := by
    intro l odd lt
    exact rows l (by rw [allowed,if_neg (by omega : a ≠ 0),if_neg (by omega : a ≠ 1)]
                     exact ⟨odd,lt⟩)
  cases double
  · exact single_large om hm (pow_dvd_pow 2 le) rfl all
  · by_cases mid : a = 2
    · subst a
      exact double_mid om hm (all 1 ⟨0,rfl⟩ (by decide))
    · obtain ⟨u,hu⟩ : ∃ u, a = u+1 := ⟨a-1, by omega⟩
      have leu : 2 ≤ u := by omega
      apply double_large om hm (pow_dvd_pow 2 leu) rfl (delta:=delta)
      intro l odd lt
      rw [← pow_succ',← hu]
      apply all l odd
      simpa only [if_true,hu,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)] using lt

#print axioms flat_sum
#print axioms odd_sum
#print axioms single_slots
#print axioms double_slots
#print axioms half_rows
#print axioms single_large
#print axioms double_large
#print axioms single_small
#print axioms double_small
#print axioms double_mid
#print axioms raw

end FirstPrimes.LiftRows
