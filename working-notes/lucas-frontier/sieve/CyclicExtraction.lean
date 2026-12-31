import LiftRows
import SplitFamilies
import LocalSplit

/-! Coefficient extraction in the binary quotient S^e = 1, §§3–4
and §6 of split-four.md. Multiplication by 1 + t S^s is a two-term
cyclic recurrence. This file starts with those division equations,
without assuming a geometric-series formula for the quotients.

Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.CyclicExtraction
open LiftRows
variable {K : Type*} [Field K] [CharP K 2] {e l : ℕ}
  {t z : K} {s : ZMod e} {double delta : Bool}

def Division (s : ZMod e) (t : K) (x b : ZMod e → K) : Prop :=
  ∀ i, b i + t * b (i-s) = x i

variable [NeZero e]

def impulse (i : ZMod e) : K := if i = 0 then 1 else 0

noncomputable def geometric (s : ZMod e) (t : K) (i : ZMod e) : K :=
  atom e (s⁻¹ * i).val t

/-- The inverse of 1 + t S^s. At the wrap the two numerators
add to exactly the denominator. -/
theorem inverse (hs : IsUnit s) (ht : 1+t^e ≠ 0) :
    Division s t impulse (geometric s t) := by
  intro i
  unfold geometric atom impulse
  rw [mul_sub, ZMod.inv_mul_of_unit _ hs, ← mul_div_assoc, ← add_div]
  by_cases hi : i = 0
  · rw [if_pos hi,hi,mul_zero,zero_sub, show (-1 : ZMod e).val = e-1 by
      have eq : (-1 : ZMod e) = ↑(e-1) := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne e)), ZMod.natCast_self, Nat.cast_one, zero_sub]
      rw [eq, ZMod.val_cast_of_lt (by have := NeZero.ne e; omega)],ZMod.val_zero,pow_zero,
      ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne e)), div_self ht]
  have nz : s⁻¹ * i ≠ 0 := by
    intro h
    apply hi
    simpa [← mul_assoc,ZMod.mul_inv_of_unit _ hs] using congrArg (s * ·) h
  have pos := ZMod.val_pos.mpr nz
  have lt := ZMod.val_lt (s⁻¹ * i)
  haveI : Fact (1 < e) := ⟨by omega⟩
  rw [if_neg hi, ZMod.val_sub (by rwa [ZMod.val_one]), ZMod.val_one,
    ← pow_succ', Nat.sub_add_cancel pos, CharTwo.add_self_eq_zero, zero_div]

omit [NeZero e] in
/-- The denominator condition is sufficient even for arbitrary s. -/
theorem unique {x b c : ZMod e → K} (ht : 1+t^e ≠ 0)
    (hb : Division s t x b) (hc : Division s t x c) : b = c := by
  let d := fun i => b i + c i
  have step (i) : d i = t * d (i-s) := by
    apply add_right_cancel (b := t * d (i-s))
    unfold d
    rw [CharTwo.add_self_eq_zero,mul_add,add_add_add_comm,hb,hc,CharTwo.add_self_eq_zero]
  have iter (r : ℕ) (i) : d i = t^r * d (i-r*s) := by
    induction r generalizing i with
    | zero => simp
    | succ r ih =>
      rw [step i,ih (i-s),pow_succ',mul_assoc,Nat.cast_succ,add_mul,one_mul,
        add_comm (_ * s),sub_add_eq_sub_sub]
  funext i
  have eq := iter e i
  rw [ZMod.natCast_self,zero_mul,sub_zero] at eq
  have zero : (1+t^e)*d i = 0 := by
    rw [add_mul,one_mul,← eq,CharTwo.add_self_eq_zero]
  exact sub_eq_zero.mp ((CharTwo.sub_eq_add _ _).trans ((mul_eq_zero.mp zero).resolve_left ht))

/-- Multiplication by z S^l c for either reduced coefficient c. -/
def applyC (l : ℕ) (double delta : Bool) (z : K) (v : ZMod e → K) (i : ZMod e) : K :=
  z * (if double then v (i-l-↑(e/4)) + v (i-l-↑(3*(e/4))) else
    v (i-l-↑(if delta then e/2 else 0)))

omit [CharP K 2] [NeZero e] in
theorem transform {x b : ZMod e → K} (hb : Division s t x b) :
    Division s t (applyC l double delta z x) (applyC l double delta z b) := by
  intro i
  have shift (u : ZMod e) : i-s-l-u = i-l-u-s := by ring
  unfold Division at hb
  cases double <;> simp only [applyC, Bool.false_eq_true, if_false, if_true, shift, ← hb] <;> ring

theorem solve {b : ZMod e → K} (hs : IsUnit s) (ht : 1+t^e ≠ 0)
    (hb : Division s t (applyC l double delta z impulse) b) :
    b = applyC l double delta z (geometric s t) :=
  unique ht hb (transform (inverse hs ht))

omit [NeZero e] in
theorem slot_val (hl : l < e) {u : ℕ} (hu : u < e) :
    (↑(e/2) - l - u : ZMod e).val = slot e l u := by
  unfold slot
  rw [← ZMod.val_natCast, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
    Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add]

omit [NeZero e] in
/-- The correction at zero is x itself. It cancels for any pair
of binomials, even if their S exponents differ. -/
theorem cancel {x b c : ZMod e → K} {r : ZMod e} {u : K}
    (hb : Division s t x b) (hc : Division r u x c) (i : ZMod e) :
    t * b (i-s) + u * c (i-r) = b i + c i := by
  have eq : b i + t * b (i-s) + (c i + u * c (i-r)) = 0 := by
    rw [hb i,hc i,CharTwo.add_self_eq_zero]
  rw [add_add_add_comm, ← CharTwo.sub_eq_add] at eq
  exact (sub_eq_zero.mp eq).symm

omit [CharP K 2] [NeZero e] in
theorem geo_slot (hl : l < e) {u : ℕ} (hu : u < e) :
    geometric 1 t (↑(e/2) - l - u : ZMod e) = atom e (slot e l u) t := by
  have hinv := ZMod.inv_mul_of_unit (1 : ZMod e) isUnit_one
  rw [mul_one] at hinv
  rw [geometric,hinv,one_mul,slot_val hl hu]

omit [CharP K 2] in
theorem geo_slot_three (hl : l < e) {u : ℕ} (hu : u < e) :
    geometric 3 t (↑(e/2) - l - u : ZMod e) =
    atom e (LargeTwo.third e (slot e l u)) t := by
  rw [geometric,LargeTwo.third,← slot_val hl hu, ZMod.natCast_zmod_val]

theorem row_at {b : ZMod e → K} (hl : l < e) (ht : 1+t^e ≠ 0)
    (hb : Division 1 t (applyC l double delta z impulse) b) :
    b (↑(e/2)) = z * row e l double delta t := by
  rw [solve isUnit_one ht hb,applyC,row]
  cases double
  · simp only [Bool.false_eq_true,if_false]
    rw [geo_slot hl (by split <;> omega)]
  · rw [if_pos rfl,if_pos rfl,geo_slot hl (by omega),geo_slot hl (by omega)]

/-- Equation (5) with z denoting the scalar z^j from the paper. -/
theorem eq_five {b c : ZMod e → K} (hl : l < e) (ht : 1+t^e ≠ 0)
    (hb : Division 1 t (applyC l double delta z impulse) b)
    (hc : Division 1 (t^2) (applyC l double delta z impulse) c) :
    t*b (↑(e/2)-1) + t^2*c (↑(e/2)-1) =
    z * (row e l double delta t + row e l double delta (t^2)) := by
  have ht' : 1 + (t^2)^e ≠ 0 := by
    rw [← pow_mul,mul_comm,pow_mul,← one_pow 2 (M := K),← CharTwo.add_sq]
    exact pow_ne_zero _ ht
  rw [cancel hb hc,row_at hl ht hb,row_at hl ht' hc,mul_add]

noncomputable def rowThree (e l : ℕ) (double delta : Bool) (t : K) : K :=
  if double then
    atom e (LargeTwo.third e (slot e l (e/4))) t +
    atom e (LargeTwo.third e (slot e l (3*(e/4)))) t
  else atom e (LargeTwo.third e (slot e l (if delta then e/2 else 0))) t

/-- The two binomial contributions of V' in §6. The monomial S⁻¹
in V' is separate from these two contributions. -/
theorem alternate {b c : ZMod e → K} (hl : l < e) (ht : 1+t^e ≠ 0)
    (cop : Nat.Coprime 3 e)
    (hb : Division 1 t (applyC l double delta z impulse) b)
    (hc : Division 3 t (applyC l double delta z impulse) c) :
    t*b (↑(e/2)-1) + t*c (↑(e/2)-3) =
    z * (row e l double delta t + rowThree e l double delta t) := by
  have unit : IsUnit (3 : ZMod e) := by
    simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 3 e).mpr cop
  rw [cancel hb hc,row_at hl ht hb,solve unit ht hc,mul_add,applyC,rowThree]
  cases double
  · simp only [Bool.false_eq_true,if_false]
    rw [geo_slot_three hl (by split <;> omega)]
  · simp only [if_true]
    rw [geo_slot_three hl (by omega),geo_slot_three hl (by omega)]

omit [NeZero e] in
theorem third_shift (k r : ℕ) :
    LargeTwo.third e (k + r*e) = LargeTwo.third e k := by
  simp only [LargeTwo.third,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero]

theorem third_pair {k : ℕ} (hk : k < e) (cop : Nat.Coprime 3 (2*e)) :
    let h := LargeTwo.third e k
    (LargeTwo.third (2*e) k = h ∧ LargeTwo.third (2*e) (k+e) = h+e) ∨
    (LargeTwo.third (2*e) k = h+e ∧ LargeTwo.third (2*e) (k+e) = h) := by
  intro h
  have hl : h < e := ZMod.val_lt _
  have unit : IsUnit (3 : ZMod e) := by
    have cp : Nat.Coprime 3 e := Nat.Coprime.of_dvd_right (dvd_mul_left e 2) cop
    simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 3 e).mpr cp
  have mod : 3*h % e = k := by
    rw [← ZMod.val_natCast,Nat.cast_mul,Nat.cast_ofNat]
    unfold h LargeTwo.third
    rw [ZMod.natCast_zmod_val,← mul_assoc,ZMod.mul_inv_of_unit _ unit,one_mul,
      ZMod.val_cast_of_lt hk]
  have one := LargeTwo.third_triple cop (by omega : h < 2*e)
  have two := LargeTwo.third_triple cop (by omega : h+e < 2*e)
  have cases : 3*h = k ∨ 3*h = k+e ∨ 3*h = k+2*e := by
    by_cases h1 : 3*h < e
    · rw [Nat.mod_eq_of_lt h1] at mod
      exact Or.inl mod
    rw [Nat.mod_eq_sub_mod (by omega)] at mod
    by_cases h2 : 3*h-e < e
    · rw [Nat.mod_eq_of_lt h2] at mod
      omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at mod
    omega
  rcases cases with eq|eq|eq
  · left
    rw [show 3*(h+e) = k+e+1*(2*e) by omega, third_shift] at two
    exact ⟨eq ▸ one,two⟩
  · right
    rw [show 3*(h+e) = k+2*(2*e) by omega, third_shift] at two
    exact ⟨two,eq ▸ one⟩
  · left
    rw [show 3*(h+e) = k+e+2*(2*e) by omega, third_shift] at two
    rw [show 3*h = k+1*(2*e) by omega,third_shift] at one
    exact ⟨one,two⟩

open Finset SplitFamilies FiniteTwo
variable {a N M D₀ : ℕ}

omit [CharP K 2] [NeZero e] in
/-- The monomial S⁻¹ in V' contributes zero for all odd lifts. -/
theorem monomial_zero (he : 8 ∣ e) (hl : l < e) (ol : Odd l) :
    applyC (e:=e) l double delta z impulse (↑(e/2)) = 0 := by
  have zero (u : ℕ) (hu : u < e) (eu : Even u) :
      impulse (↑(e/2)-l-u : ZMod e) = (0 : K) := by
    apply if_neg
    intro h
    have dv : e ∣ 2*e+e/2-l-u := Nat.dvd_of_mod_eq_zero (by
      change slot e l u = 0
      rw [← slot_val hl hu,h,ZMod.val_zero])
    have d := dvd_trans (by decide : 2 ∣ 8) (dvd_trans he dv)
    rw [Nat.dvd_iff_mod_eq_zero] at d he
    rw [Nat.even_iff] at eu
    rw [Nat.odd_iff] at ol
    omega
  rw [Nat.dvd_iff_mod_eq_zero] at he
  unfold applyC
  split
  · rw [zero _ (by omega) (Nat.even_iff.mpr (by omega)),
      zero _ (by omega) (Nat.even_iff.mpr (by omega)),add_zero,mul_zero]
  · rw [zero _ (by split <;> omega) (Nat.even_iff.mpr (by split <;> omega)),mul_zero]

omit [NeZero e] in
theorem combine_pair {i j k : ℕ} (ht : IsPrimitiveRoot t M) (hm : 1 < M)
    (cop : M.Coprime e) (hit : (i=k ∧ j=k+e) ∨ (i=k+e ∧ j=k)) :
    atom (2*e) i t + atom (2*e) j t = atom e k t := by
  unfold atom
  rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [← add_div,LargeTwo.combine ht hm cop]
  · rw [add_comm,← add_div,LargeTwo.combine ht hm cop]

theorem double_fold {k : ℕ} (hk : k < e) (ht : IsPrimitiveRoot t M) (hm : 1 < M)
    (cop : M.Coprime e) (c3 : Nat.Coprime 3 (2*e))
    (hit : let i := slot (2*e) l (2*e/4)
           let j := slot (2*e) l (3*(2*e/4))
           (i=k ∧ j=k+e) ∨ (i=k+e ∧ j=k)) :
    row (2*e) l true delta t + rowThree (2*e) l true delta t =
      atom e k t + atom e (LargeTwo.third e k) t := by
  simp only [row,rowThree,if_true]
  rw [combine_pair ht hm cop hit]
  congr 1
  apply combine_pair ht hm cop
  have pair := third_pair hk c3
  rcases hit with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂]; exact pair
  · rw [h₁,h₂]; rcases pair with ⟨x,y⟩|⟨x,y⟩
    · exact Or.inr ⟨y,x⟩
    · exact Or.inl ⟨y,x⟩

/-- Local coefficient before solving the two division equations.
For pure powers of two include the S⁻¹ contribution of V'. -/
def Value (e l : ℕ) [NeZero e] (double delta pure : Bool) (z t v : K) : Prop :=
  let x := applyC (e:=e) l double delta z impulse
  ∃ b c : ZMod e → K, Division 1 t x b ∧
    if pure then Division 3 t x c ∧
      v = x (↑(e/2)) + (t*b (↑(e/2)-1) + t*c (↑(e/2)-3))
    else Division 1 (t^2) x c ∧ v = t*b (↑(e/2)-1) + t^2*c (↑(e/2)-1)

/-- The input is a single common sum over the primitive roots.
Building these sums from the local arithmetic is a separate obligation. -/
def Data (K : Type*) [Field K] (M N a : ℕ) (double delta : Bool) : Prop :=
  let e := max 4 (2^a)
  letI : NeZero e := ⟨by unfold e; omega⟩
  ∃ C : K, ∀ l, allowed a e double l → ∀ j : ℕ, j.Coprime N →
    ∃ v : K → K, (∀ t ∈ primitiveRoots M K,
      Value e l double delta (decide (N=1)) (t^((M/N)*j)) t (v t)) ∧
      ∑ t ∈ primitiveRoots M K, v t = C

theorem allowed_lt (hl : allowed a (max 4 (2^a)) double l) : l < max 4 (2^a) := by
  unfold allowed at hl
  split at hl
  · omega
  split at hl
  · omega
  split at hl <;> omega

theorem to_common (om : Odd M) (hm : 1 < M) (hn : N ≠ 1)
    (data : Data K M N a double delta) : Common K M N a double delta := by
  letI : NeZero (max 4 (2^a)) := ⟨by omega⟩
  obtain ⟨C,h⟩ := data
  refine ⟨C,?_⟩
  intro l hl j hj
  obtain ⟨v,hv,sum⟩ := h l hl j hj
  refine Eq.trans ?_ sum
  apply sum_congr rfl
  intro t ht
  have w := hv t ht
  simp only [Value,decide_eq_true_eq,hn,if_false] at w
  obtain ⟨b,c,hb,hc,eq⟩ := w
  have cp : M.Coprime (max 4 (2^a)) := by
    rcases le_total 4 (2^a) with le|le
    · rw [max_eq_right le]
      exact (Nat.coprime_two_right.mpr om).pow_right a
    · rw [max_eq_left le]
      exact (Nat.coprime_two_right.mpr om).pow_right 2
  exact ((eq.trans (eq_five (allowed_lt hl)
    (LargeTwo.denom_ne (isPrimitiveRoot_of_mem_primitiveRoots ht) hm cp) hb hc))).symm

theorem to_required {E : ℕ} [NeZero E] (he : 4 ∣ E)
    (ea : 2^a = if double then 2*E else E) (lo : 8 ≤ 2^a)
    (om : Odd M) (hm : 1 < M)
    (data : Data K M 1 a double delta) : Required K M 1 E := by
  letI : NeZero (max 4 (2^a)) := ⟨by omega⟩
  obtain ⟨C,h⟩ := data
  rw [Required,if_pos rfl]
  refine ⟨C,?_⟩
  intro k ok lk
  have big : 3 ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp lo
  have cp := (Nat.coprime_two_right.mpr om).pow_right a
  have c3 := (Nat.coprime_two_right.mpr (by decide : Odd 3)).pow_right a
  have eight : 8 ∣ 2^a := pow_dvd_pow 2 big
  have eq : max 4 (2^a) = 2^a := max_eq_right (by omega)
  have all (l : ℕ) (ol : Odd l) (lt : l < E) :
      ∑ t ∈ primitiveRoots M K, (row (2^a) l double delta t + rowThree (2^a) l double delta t) = C := by
    have hl : allowed a (max 4 (2^a)) double l := by
      rw [eq,allowed,if_neg (by omega),if_neg (by omega),ea]
      cases double <;> simp only [Bool.false_eq_true,if_false,if_true] <;> exact ⟨ol,by omega⟩
    obtain ⟨v,hv,sum⟩ := h l hl 1 (by simp)
    refine Eq.trans ?_ sum
    apply sum_congr rfl
    intro t ht
    have w := hv t ht
    have root := isPrimitiveRoot_of_mem_primitiveRoots ht
    simp only [Value,decide_eq_true_eq,if_true,Nat.div_one,mul_one,root.pow_eq_one] at w
    obtain ⟨b,c,hb,hc,eqv⟩ := w
    have cop : M.Coprime (max 4 (2^a)) := by rwa [eq]
    have cop3 : Nat.Coprime 3 (max 4 (2^a)) := by rwa [eq]
    rw [eqv,monomial_zero (by rwa [eq]) (allowed_lt hl) ol,zero_add,
      alternate (allowed_lt hl) (LargeTwo.denom_ne root hm cop) cop3 hb hc,one_mul,eq]
  rw [LargeTwo.g,LargeTwo.g,← sum_add_distrib]
  change ∑ t ∈ primitiveRoots M K, (atom E k t + atom E (LargeTwo.third E k) t) = C
  cases double
  · obtain ⟨l,ol,lt,hit⟩ := single_slots he delta lk ok
    have target := all l ol lt
    simp only [Bool.false_eq_true,if_false] at ea
    simpa only [ea,row,rowThree,Bool.false_eq_true,if_false,hit] using target
  · obtain ⟨l,ol,lt,hit⟩ := double_slots he lk ok
    refine Eq.trans ?_ (all l ol lt)
    simp only [if_true] at ea
    rw [ea] at cp c3 ⊢
    apply sum_congr rfl
    intro t ht
    exact (double_fold lk (isPrimitiveRoot_of_mem_primitiveRoots ht) hm
      (cp.of_dvd_right (dvd_mul_left E 2)) c3 hit).symm

/-- The coefficient-vector input suffices for both branches of
SplitFamilies.Observations, including the two-term pure-power test. -/
theorem observations (on : Odd N) (hd : D₀ = 1 ∨ D₀ = 3)
    (lo : firstIndex double ≤ 2^a*N)
    (root : ∃ t : K, IsPrimitiveRoot t (conductor N D₀))
    (data : Data K (conductor N D₀) N a double delta) :
    Observations K a N D₀ double := by
  refine ⟨root,?_⟩
  by_cases hn : N = 1
  · subst N
    rw [if_pos rfl]
    have low := lower lo
    rw [mul_one] at low
    have big : 3 ≤ reduced a double :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have ba : reduced a double ≤ a := by unfold reduced; split <;> omega
    have ea : 2^a = if double then 2*2^(reduced a double) else 2^(reduced a double) := by
      cases double
      · rfl
      · cases a with
        | zero => exact absurd big (by decide)
        | succ i => exact pow_succ' 2 i
    have div : 4 ∣ 2^(reduced a double) := pow_dvd_pow 2 (by omega : 2 ≤ reduced a double)
    have high : 8 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ a)
    have eq : conductor 1 D₀ = 3 := by rcases hd with rfl|rfl <;> decide
    exact to_required div ea high (by rw [eq]; decide) (by rw [eq]; decide) data
  rw [if_neg hn]
  have odd : Odd (conductor N D₀) := by
    rw [conductor, if_neg hn]
    have od : Odd D₀ := by rcases hd with rfl|rfl <;> decide
    exact Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr
      (on.mul od)).of_dvd_left (Nat.lcm_dvd_mul _ _))
  have hm : 1 < conductor N D₀ := by
    have l : 1 < N := by have := on.pos; omega
    apply lt_of_lt_of_le l
    apply Nat.le_of_dvd odd.pos
    rw [conductor, if_neg hn]
    exact Nat.dvd_lcm_left _ _
  exact ⟨delta,to_common odd hm hn data⟩

theorem impossible [NeZero N] (on : Odd N) (hd : D₀ = 1 ∨ D₀ = 3)
    (lo : firstIndex double ≤ 2^a*N)
    (root : ∃ t : K, IsPrimitiveRoot t (conductor N D₀)) :
    ¬Data K (conductor N D₀) N a double delta :=
  fun h => incompatible on hd lo (observations on hd lo root h)


section Local
open LocalSplit
variable {A k B : Type} [CommRing A] [Field k] [CharP k 2] [CommRing B] [CharP B 2]
    {O : ℕ → Type} [∀ n, CommRing (O n)] [∀ n, IsDomain (O n)]
    [∀ n, CharZero (O n)] [∀ n, IsLocalRing (O n)]
    {T : Tower A k B O} {n m : ℕ} {t₀ x : O n} {u w : k}

/-- Ordinary coordinate properties required of a reduction in the S-basis.
The scalar t₀ acts on the residue coefficients by u. -/
structure Coordinates (T : Tower A k B O) (n : ℕ) (t₀ : O n) (u : k) where
  coeff : O n →+ (ZMod (2^(n+1)) → k)
  shift : ∀ x i, coeff (x*T.S n) i = coeff x (i-1)
  scalar : ∀ x i, coeff (x*t₀) i = u * coeff x i
  expansion : ∀ x, ∃ y, x =
    (∑ j ∈ range (2^(n+1)), T.embedding n (T.lift (coeff x j))*T.S n^j) + 2*y

omit [∀ n, IsDomain (O n)] [∀ n, CharZero (O n)] [∀ n, IsLocalRing (O n)] [CharP B 2] in
theorem divide_map (C : Coordinates T n t₀ u) {b v : O n}
    {r : ZMod (2^(n+1))} {d : k} (act : ∀ i, C.coeff (b*v) i = d*C.coeff b (i-r))
    (eq : b*(1-v) = x) :
    Division r d (C.coeff x) (C.coeff b) := by
  intro i
  rw [← eq,mul_sub,mul_one,map_sub,Pi.sub_apply,CharTwo.sub_eq_add (C.coeff b i),act]

/-- Obtain the exact unsummed coefficient input to Data from the
local pairing for the ordinary quotient. -/
theorem local_five (C : Coordinates T n t₀ u) (j : ℕ) (V b c : O n)
    (ht : t₀^(2*m+1) = 1) (hV : IsUnit V)
    (w₁ : IsUnit (1-T.S n*t₀)) (w₂ : IsUnit (1-T.S n*t₀^2))
    (eq : V*(1-T.S n*t₀) = t₀^j*(1-T.S n*t₀^2))
    (e₁ : b*(1-T.S n*t₀) = x) (e₂ : c*(1-T.S n*t₀^2) = x)
    (hx : C.coeff x = applyC l double delta w impulse) :
    ∃ v : k, Value (2^(n+1)) l double delta false w u v ∧
      (T.pair n).bit (1+2*x) V = T.tr v := by
  have act (b : O n) (i) : C.coeff (b*(T.S n*t₀)) i = u*C.coeff b (i-1) := by
    rw [← mul_assoc,C.scalar,C.shift]
  have act₂ (i) : C.coeff (c*(T.S n*t₀^2)) i = u^2*C.coeff c (i-1) := by
    rw [pow_two,← mul_assoc (T.S n),← mul_assoc,C.scalar,act,pow_two,mul_assoc]
  have hb := divide_map C (act b) e₁
  have hc := divide_map C act₂ e₂
  rw [hx] at hb hc
  let y := b*(T.S n*t₀)+c*(T.S n*t₀^2)
  refine ⟨C.coeff y (↑(2^n : ℕ)),⟨C.coeff b,C.coeff c,hb,?_⟩,?_⟩
  · simp only [Bool.false_eq_true,if_false]
    refine ⟨hc,?_⟩
    rw [show 2^(n+1)/2 = 2^n by rw [pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]]
    unfold y
    rw [map_add,Pi.add_apply,act,act₂]
  · exact T.quotientBit n m j x t₀ V b c ht hV w₁ w₂ eq e₁ e₂
      (fun i => C.coeff y i) (C.expansion y)

/-- For V' apply the binomial comparison to V'S, then add back
the S contribution. No parity restriction is needed until summation. -/
theorem local_alternate (C : Coordinates T n t₀ u) (V b c : O n)
    (ht : t₀^(2*m+1) = 1) (hV : IsUnit V)
    (w₁ : IsUnit (1-T.S n*t₀)) (w₂ : IsUnit (1-T.S n^3*t₀))
    (eq : V*T.S n*(1-T.S n*t₀) = 1-T.S n^3*t₀)
    (e₁ : b*(1-T.S n*t₀) = x) (e₂ : c*(1-T.S n^3*t₀) = x)
    (hx : C.coeff x = applyC l double delta w impulse) :
    ∃ v : k, Value (2^(n+1)) l double delta true w u v ∧
      (T.pair n).bit (1+2*x) V = T.tr v := by
  have act (i) : C.coeff (b*(T.S n*t₀)) i = u*C.coeff b (i-1) := by
    rw [← mul_assoc,C.scalar,C.shift]
  have act₃ (i) : C.coeff (c*(T.S n^3*t₀)) i = u*C.coeff c (i-3) := by
    rw [← mul_assoc,C.scalar,show T.S n ^ 3 = T.S n * T.S n * T.S n by ring,
      ← mul_assoc,← mul_assoc,C.shift,C.shift,C.shift,show i-1-1-1 = i-3 by ring]
  have hb := divide_map C act e₁
  have hc := divide_map C act₃ e₂
  rw [hx] at hb hc
  let y := b*(T.S n*t₀)+c*(T.S n^3*t₀)
  refine ⟨C.coeff x (↑(2^n : ℕ)) + C.coeff y (↑(2^n : ℕ)),
    ⟨C.coeff b,C.coeff c,hb,?_⟩,?_⟩
  · simp only [if_true]
    refine ⟨hc,?_⟩
    rw [show 2^(n+1)/2 = 2^n by rw [pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)],hx]
    unfold y
    rw [map_add,Pi.add_apply,act,act₃]
  · obtain ⟨hu,hs⟩ := oddSquare ht
    have hbit := T.testBit n x (V*T.S n) _ _ b c 1 (t₀^(m+1)) (T.S n*t₀^(m+1))
      (hV.mul (T.unit n)) isUnit_one (hu.pow _) ((T.unit n).mul (hu.pow _))
      (congrArg (T.S n * ·) hs) (by rw [mul_pow,← hs]; ring)
      w₁ w₂ (by rw [eq,one_pow,mul_one]) e₁ e₂ (fun i => C.coeff y i) (C.expansion y)
    rw [(T.pair n).right ((T.pair n).unit x).ne_zero hV.ne_zero (T.unit n).ne_zero] at hbit
    have hxbit := T.coeffBit n x (fun i => C.coeff x i) (C.expansion x)
    change (T.pair n).bit (1+2*x) (T.S n) = _ at hxbit
    rw [map_add,← hxbit,← hbit,add_comm _ (_ + _),add_assoc,CharTwo.add_self_eq_zero,add_zero]

omit [∀ n, IsDomain (O n)] [∀ n, CharZero (O n)] [∀ n, IsLocalRing (O n)]
    [CharP B 2] in
/-- Reduction of x when c is congruent to the stated sum of monomials.
The error 2y may depend on the chosen lift. -/
theorem input (C : Coordinates T n t₀ u) (h1 : C.coeff 1 = impulse) (j : ℕ)
    (y : O n) (h : x = t₀^j * T.S n^l *
      (if double then T.S n^(2^(n+1)/4) + T.S n^(3*(2^(n+1)/4))
        else T.S n^(if delta then 2^(n+1)/2 else 0)) + 2*y)
    : C.coeff x = applyC l double delta (u^j) impulse := by
  have scalar (r : ℕ) (i) : C.coeff (t₀^r) i = u^r * impulse i := by
    induction r with
    | zero => rw [pow_zero,h1,pow_zero,one_mul]
    | succ r ih => rw [pow_succ t₀ r,C.scalar,ih,pow_succ' u r,mul_assoc]
  have shift (a : O n) (r : ℕ) (i) :
      C.coeff (a*T.S n^r) i = C.coeff a (i-↑r) := by
    induction r generalizing i with
    | zero => simp
    | succ r ih =>
      rw [pow_succ (T.S n) r,← mul_assoc,C.shift,ih,Nat.cast_succ r,add_comm _ (1 : ZMod (2^(n+1))),
        sub_add_eq_sub_sub]
  have mon (r : ℕ) (i) :
      C.coeff (t₀^j*T.S n^l*T.S n^r) i = u^j*impulse (i-(↑l : ZMod (2^(n+1)))-(↑r : ZMod (2^(n+1)))) := by
    rw [shift,shift,scalar,sub_right_comm]
  funext i
  rw [h,two_mul,map_add,map_add,Pi.add_apply,Pi.add_apply,CharTwo.add_self_eq_zero,add_zero]
  cases double
  · simp only [applyC,Bool.false_eq_true,if_false,mon]
  · simp only [applyC,if_true,mul_add,map_add,Pi.add_apply,mon]

end Local

#print axioms inverse
#print axioms unique
#print axioms eq_five
#print axioms alternate
#print axioms monomial_zero
#print axioms third_pair
#print axioms double_fold
#print axioms to_required
#print axioms observations
#print axioms impossible
#print axioms local_five
#print axioms local_alternate
#print axioms input
end FirstPrimes.CyclicExtraction
