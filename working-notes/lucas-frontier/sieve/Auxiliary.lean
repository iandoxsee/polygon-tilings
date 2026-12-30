import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Auxiliary-prime criterion for a signed square class of a homogeneous cyclotomic value.
Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with formalization. -/

namespace FirstPrimes.Auxiliary
open Polynomial

variable {K : Type*} [Field K] {H q l L : ℕ}

theorem reciprocal [IsAlgClosed K] [NeZero (H : K)] (hH : 1 < H)
    {x : K} (hx : x ≠ 0) :
    eval x⁻¹ (cyclotomic H K) = (x⁻¹)^H.totient * eval x (cyclotomic H K) := by
  have hh : 0 < H := by omega
  have hd : (cyclotomic H K).natDegree ≠ 0 := by
    rw [natDegree_cyclotomic]
    exact (Nat.totient_pos.mpr hh).ne'
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ (degree_ne_of_natDegree_ne hd)
  have hz' := isRoot_cyclotomic_iff.mp hz
  let S := primitiveRoots H K
  have prod (y : K) : eval y (cyclotomic H K) = ∏ u ∈ S, (y-u) := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hz', eval_prod]
    simp [S]
  have iv {u : K} (hu : u ∈ S) : u⁻¹ ∈ S :=
    (mem_primitiveRoots hh).mpr ((mem_primitiveRoots hh).mp hu).inv
  have invprod : (∏ u ∈ S, (x-u⁻¹)) = ∏ u ∈ S, (x-u) :=
    Finset.prod_bij' (fun u _ => u⁻¹) (fun u _ => u⁻¹)
      (fun _ h => iv h) (fun _ h => iv h)
      (fun _ _ => inv_inv _) (fun _ _ => inv_inv _) (fun _ _ => rfl)
  have h0 := prod 0
  rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ hH] at h0
  rw [prod, prod]
  calc
    _ = ∏ u ∈ S, (x⁻¹ * (0-u) * (x-u⁻¹)) := by
      refine Finset.prod_congr rfl fun u hu => ?_
      have hn := ((mem_primitiveRoots hh).mp hu).ne_zero hh.ne'
      rw [mul_sub, mul_right_comm x⁻¹ _ x, inv_mul_cancel₀ hx, one_mul,
        mul_assoc, zero_sub, neg_mul, mul_inv_cancel₀ hn]
      ring
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← h0, invprod,
        Finset.prod_const, mul_one, show S.card = H.totient from hz'.card_primitiveRoots]

theorem eval_primeTower (hp : q.Prime) (j : ℕ) (x : K) :
    eval x (cyclotomic (H*q^(j+1)) K) =
    eval (x^(q^j)) (cyclotomic (H*q) K) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have h : q ∣ H*q^(j+1) := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    rw [pow_succ q (j+1), ← mul_assoc, ← cyclotomic_expand_eq_cyclotomic hp h,
      expand_eval, ih, pow_succ q j, pow_mul' x]

/-- A common order multiple suffices. -/
theorem signPow {w : K} (h : w^L = 1) (hp : q.Prime)
    (hs : L ∣ q-1 ∨ L ∣ q+1) : w^q = w ∨ w^q = w⁻¹ := by
  have pow1 (m : ℕ) (d : L ∣ m) : w^m = 1 := by
    obtain ⟨n,rfl⟩ := d
    rw [pow_mul,h,one_pow]
  rcases hs with hm|hm
  · left
    have eq := pow1 _ hm
    have t := congrArg (· * w) eq
    dsimp only at t
    rwa [← pow_succ, Nat.sub_add_cancel hp.one_lt.le, one_mul] at t
  · right
    have eq := pow1 _ hm
    rw [pow_succ] at eq
    exact eq_inv_of_mul_eq_one_left eq

/-- The common divisor-free test, before extracting the Legendre symbol. -/
theorem collapse [IsAlgClosed K] [NeZero (H : K)] (hH : 2 < H) (hp : q.Prime)
    (hd : ¬ q ∣ H) (hj : ¬ H ∣ L)
    {x : K} (hx : x ≠ 0) (hxL : x^L = 1) (hs : L ∣ q-1 ∨ L ∣ q+1)
    {u : ℕ} (hu : H.totient = u + u) (j : ℕ) :
    eval x (cyclotomic (H*q^(j+1)) K) = x^(q^j*(q-1)*u) := by
  let w := x^(q^j)
  have wn : w ≠ 0 := pow_ne_zero _ hx
  have wl : w^L = 1 := by
    unfold w
    rw [← pow_mul, mul_comm, pow_mul, hxL, one_pow]
  have den : eval w (cyclotomic H K) ≠ 0 := by
    intro h
    exact hj ((isRoot_cyclotomic_iff.mp h).dvd_of_pow_eq_one _ wl)
  rw [eval_primeTower hp j x, mul_assoc, pow_mul]
  change eval w (cyclotomic (H*q) K) = w^((q-1)*u)
  apply mul_right_cancel₀ den
  rw [← eval_mul, ← cyclotomic_expand_eq_cyclotomic_mul hp hd, expand_eval, pow_mul,
    pow_sub₀ w wn hp.one_lt.le, pow_one]
  rcases signPow wl hp hs with h|h
  · rw [h, mul_inv_cancel₀ wn, one_pow, one_mul]
  · rw [h, reciprocal (by omega) wn, hu, pow_add, mul_pow]


/-- Integer coefficients are fixed, so the ratio has one of two order multiples.
Repeated roots are allowed. -/
theorem ratio_order [Fact l.Prime] [CharP K l] {P Q : ℤ} {a b : K}
    (hP : a+b = P) (hQ : a*b = Q) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a/b)^(l-1) = 1 ∨ (a/b)^(l+1) = 1 := by
  have fixed (x : ℤ) : (x : K)^l = x := by
    have h := congrArg (ZMod.castHom (dvd_refl l) K) (ZMod.pow_card (x : ZMod l))
    rwa [map_pow, map_intCast] at h
  have add : a^l + b^l = a + b := by
    rw [← add_pow_char, hP, fixed]
  have mul : a^l * b^l = a * b := by
    rw [← mul_pow, hQ, fixed]
  have roots : (a^l-a)*(a^l-b) = 0 := by
    calc
      _ = a^l*a^l - a^l*(a+b) + a*b := by ring
      _ = 0 := by rw [← add, ← mul]; ring
  rcases mul_eq_zero.mp roots with h|h
  · have ea := sub_eq_zero.mp h
    have eb := add_left_cancel ((congrArg (· + b^l) ea.symm).trans add)
    left
    have hl : 1 ≤ l := (Fact.out : l.Prime).one_lt.le
    rw [pow_sub₀ _ (div_ne_zero ha hb) hl, pow_one, div_pow, ea, eb,
        mul_inv_cancel₀ (div_ne_zero ha hb)]
  · have ea := sub_eq_zero.mp h
    have eb := add_left_cancel (((congrArg (· + b^l) ea.symm).trans add).trans (add_comm a b))
    right
    rw [pow_succ, div_pow, ea, eb, ← inv_div, inv_mul_cancel₀ (div_ne_zero ha hb)]

def signed (q : ℕ) : ℤ := (-1)^(q/2) * q

/-- Pull the sign of the candidate square class into quadratic reciprocity. -/
theorem signed_reciprocity [Fact l.Prime] [Fact q.Prime] (hl : l ≠ 2) (hq : q ≠ 2) :
    legendreSym q l = legendreSym l (signed q) := by
  have h (k : ℕ) : legendreSym l ((-1)^k) = legendreSym l (-1)^k := by
    induction k with
    | zero => simp [legendreSym.at_one]
    | succ k ih => rw [pow_succ, legendreSym.mul, ih, pow_succ]
  rw [legendreSym.quadratic_reciprocity' hl hq, signed, legendreSym.mul, h,
      legendreSym.at_neg_one hl, ZMod.χ₄_eq_neg_one_pow
        ((Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hl), pow_mul]

theorem descend_square [Fact l.Prime] [Fact q.Prime] [CharP K l]
    (hl : l ≠ 2) (hq : q ≠ 2) {z W : ℤ} (hw : (W : K) ≠ 0)
    (he : (signed q : K) * (z : K)^2 = (W : K)^2) :
    legendreSym q l = 1 := by
  let f := ZMod.castHom (dvd_refl l) K
  have eq : (signed q : ZMod l) * (z : ZMod l)^2 = (W : ZMod l)^2 := by
    apply f.injective
    rwa [map_mul, map_pow, map_pow, map_intCast, map_intCast, map_intCast]
  have wn : (W : ZMod l) ≠ 0 := by
    intro h
    apply hw
    simpa only [map_intCast, map_zero] using congrArg f h
  have ne := mul_ne_zero_iff.mp (eq.symm ▸ pow_ne_zero 2 wn :
      (signed q : ZMod l) * (z : ZMod l)^2 ≠ 0)
  rw [signed_reciprocity hl hq, legendreSym.eq_one_iff l ne.1,
      isSquare_iff_exists_sq]
  exact ⟨(W : ZMod l) / (z : ZMod l), by rw [div_pow]; exact (eq_div_iff ne.2).mpr eq⟩

def Neighbor (q L : ℕ) : Prop := L ∣ q-1 ∨ L ∣ q+1

theorem four_divides (hp : q.Prime) (hq : q ≠ 2)
    (hd : ¬ q ∣ H) (j : ℕ) {u : ℕ} (hu : H.totient = u + u) :
    (H*q^(j+1)).totient = 2*(q^j*(q-1)*u) ∧ Even (q^j*(q-1)*u) := by
  rw [Nat.totient_mul (((hp.coprime_iff_not_dvd.mpr hd).symm).pow_right _),
    Nat.totient_prime_pow_succ hp, hu]
  have odd := hp.mod_two_eq_one_iff_ne_two.mpr hq
  have even : Even (q-1) := Nat.even_iff.mpr (by omega)
  exact ⟨by ring, (even.mul_left _).mul_right _⟩

/-- If a signed q-times-square is the reduction of the homogeneous value
at index H*q^(j+1), the two order tests force l to be a square modulo q.
The roots may be repeated, and a may vanish. Order them so that b is nonzero. -/
theorem local_test [IsAlgClosed K] [Fact l.Prime] [Fact q.Prime] [CharP K l]
    (hl : l ≠ 2) (hq : q ≠ 2) (hH : 2 < H) (hd : ¬ q ∣ H) (hchar : ¬ l ∣ H)
    (h1 : ¬ H ∣ l-1) (h2 : ¬ H ∣ l+1)
    (s1 : Neighbor q (l-1)) (s2 : Neighbor q (l+1))
    {P Q z : ℤ} {a b : K} (hP : a+b = P) (hQ : a*b = Q) (hb : b ≠ 0) (j : ℕ)
    (he : (signed q : K) * (z : K)^2 = b^(H*q^(j+1)).totient *
        eval (a/b) (cyclotomic (H*q^(j+1)) K)) :
    legendreSym q l = 1 := by
  haveI : NeZero (H : K) := ⟨fun e => hchar ((CharP.cast_eq_zero_iff K l H).mp e)⟩
  have hp : q.Prime := Fact.out
  obtain ⟨u,hu⟩ := Nat.totient_even hH
  obtain ⟨ht,t,te⟩ := four_divides hp hq hd j hu
  rw [ht] at he
  by_cases ha : a = 0
  · have hP' : b = (P : K) := by simpa only [ha, zero_add] using hP
    have hh : 1 < H*q^(j+1) := lt_of_lt_of_le (by omega : 1 < H)
      (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
    rw [ha, zero_div, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ hh, mul_one,
      pow_mul', hP'] at he
    apply descend_square (K:=K) hl hq (z:=z) (W:=P^(q^j*(q-1)*u))
    · rw [Int.cast_pow, ← hP']
      exact pow_ne_zero _ hb
    · rwa [Int.cast_pow]
  obtain ⟨L, hL, nd, sg⟩ : ∃ L, (a/b)^L = 1 ∧ ¬ H ∣ L ∧ Neighbor q L := by
    rcases ratio_order (l:=l) hP hQ ha hb with h|h
    · exact ⟨_,h,h1,s1⟩
    · exact ⟨_,h,h2,s2⟩
  rw [collapse hH hp hd nd (div_ne_zero ha hb) hL sg hu j, pow_mul,
      ← mul_pow, sq b, mul_assoc b b (a/b), mul_div_cancel₀ _ hb, mul_comm b a, hQ,
      te, pow_add, ← sq ((Q : K)^t)] at he
  apply descend_square (K:=K) hl hq (z:=z) (W:=Q^t)
  · rw [Int.cast_pow, ← hQ]
    exact pow_ne_zero _ (mul_ne_zero ha hb)
  · rwa [Int.cast_pow]

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem neighbors11 [Fact q.Prime] (h : 11 < q) (h8 : q%8=1 ∨ q%8=7)
    (h3 : legendreSym q 3 = 1) (h5 : legendreSym q 5 = 1) :
    Neighbor q 10 ∧ Neighbor q 12 := by
  have hq : q ≠ 2 := by omega
  have hs : signed q = q ∧ q%8=1 ∨ signed q = -(q : ℤ) ∧ q%8=7 := by
    unfold signed
    rcases h8 with h8|h8
    · left
      rw [ZMod.neg_one_pow_div_two_of_one_mod_four (by omega : q%4=1), one_mul]
      exact ⟨rfl,h8⟩
    · right
      rw [ZMod.neg_one_pow_div_two_of_three_mod_four (by omega : q%4=3), neg_one_mul]
      exact ⟨rfl,h8⟩
  have sp (l : ℕ) [Fact l.Prime] (hl : l ≠ 2) (lt : l < q)
      (he : legendreSym q l = 1) : IsSquare (signed q : ZMod l) := by
    have hn : (signed q : ZMod l) ≠ 0 := by
      rcases hs with h|h
      · rw [h.1, Int.cast_natCast]
        exact ZMod.prime_ne_zero l q lt.ne
      · rw [h.1, Int.cast_neg, neg_ne_zero, Int.cast_natCast]
        exact ZMod.prime_ne_zero l q lt.ne
    rwa [← legendreSym.eq_one_iff _ hn, ← signed_reciprocity hl hq]
  have b3 := sp 3 (by decide) (by omega) h3
  have b5 := sp 5 (by decide) (by omega) h5
  have t3 : ∀ x y : ZMod 3, x = y*y → x=0 ∨ x=1 := by decide
  have t5 : ∀ x y : ZMod 5, (x = y*y ∨ -x = y*y) → x=0 ∨ x=1 ∨ x=4 := by decide
  obtain ⟨y,hy⟩ := b3
  obtain ⟨z,hz⟩ := b5
  have t : (q : ZMod 5)=0 ∨ (q : ZMod 5)=1 ∨ (q : ZMod 5)=4 := by
    apply t5 _ z
    rcases hs with hp|hm
    · left; simpa [hp.1] using hz
    · right; simpa [hm.1] using hz
  have nz5 := ZMod.prime_ne_zero 5 q (by omega)
  have nz3 := ZMod.prime_ne_zero 3 q (by omega)
  constructor
  · have he : (q : ZMod 5)=(↑(1:ℕ)) ∨ (q : ZMod 5)=(↑(4:ℕ)) := by
      simpa using t.resolve_left nz5
    rw [ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff'] at he
    unfold Neighbor
    omega
  · have hv := t3 _ _ hy
    unfold Neighbor
    rcases hs with hp|hm
    · rw [hp.1, Int.cast_natCast] at hv
      have he : (q : ZMod 3) = (↑(1:ℕ)) := by simpa using hv.resolve_left nz3
      rw [ZMod.natCast_eq_natCast_iff'] at he
      omega
    · rw [hm.1, Int.cast_neg, Int.cast_natCast] at hv
      have he : (q : ZMod 3) = (↑(2:ℕ)) :=
        by
          have hi := congrArg Neg.neg (hv.resolve_left (neg_ne_zero.mpr nz3))
          rw [neg_neg] at hi
          exact hi.trans (by decide)
      rw [ZMod.natCast_eq_natCast_iff'] at he
      omega

/-- A local expression for the signed square class, not a square hypothesis
on a reduced polynomial with a denominator already cancelled. -/
def LocalExpression (P Q z : ℤ) (H q j l : ℕ) [Fact l.Prime] : Prop :=
  ∃ a b : AlgebraicClosure (ZMod l), a+b = P ∧ a*b = Q ∧ b ≠ 0 ∧
    (signed q : AlgebraicClosure (ZMod l)) * (z : AlgebraicClosure (ZMod l))^2 =
      b^(H*q^(j+1)).totient * eval (a/b)
        (cyclotomic (H*q^(j+1)) (AlgebraicClosure (ZMod l)))

theorem old_divisor [Fact q.Prime] [Fact l.Prime] (hl : l ≠ 2) (hq : q ≠ 2)
    (hret : (H : ℤ) ∣ signed q - 1) (hd : l ∣ H) : legendreSym q l = 1 := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (signed q-1) l).mpr
    (dvd_trans (by exact_mod_cast hd : (l : ℤ) ∣ (H : ℤ)) hret)
  rw [Int.cast_sub, Int.cast_one, sub_eq_zero] at h
  have hn : (signed q : ZMod l) ≠ 0 := h.symm ▸ one_ne_zero
  rw [signed_reciprocity hl hq, legendreSym.eq_one_iff l hn, h]
  exact ⟨1, by simp⟩

theorem four_tests [Fact q.Prime] (h : 11 < q) (h8 : q%8=1 ∨ q%8=7)
    (hd : ¬ q ∣ H) (hret : (H : ℤ) ∣ signed q - 1)
    (hH : 12 < H ∨ H = 9) {P Q z : ℤ} {j : ℕ}
    (red : ∀ l : ℕ, [Fact l.Prime] → 2 < l → l ≤ 11 → ¬ l ∣ H →
      LocalExpression P Q z H q j l) :
    legendreSym q 3 = 1 ∧ legendreSym q 5 = 1 ∧
    legendreSym q 7 = 1 ∧ legendreSym q 11 = 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  have step (l : ℕ) [Fact l.Prime] (hl : 2 < l) (hb : l ≤ 11)
      (hc : ¬ 9 ∣ l-1) (he : ¬ 9 ∣ l+1)
      (s : Neighbor q (l-1)) (t : Neighbor q (l+1)) :
      legendreSym q l = 1 := by
    by_cases d : l ∣ H
    · exact old_divisor hl.ne' (by omega) hret d
    obtain ⟨a,b,hP,hQ,hb',hr⟩ := red l hl hb d
    have no (v : ℕ) (hv : 0 < v) (hv' : v ≤ 12) (n : ¬ 9 ∣ v) : ¬ H ∣ v := by
      intro dv
      have vge := Nat.le_of_dvd hv dv
      have hh : H = 9 := by omega
      exact n (hh ▸ dv)
    exact local_test hl.ne' (by omega) (by omega) hd d
      (no _ (by omega) (by omega) hc) (no _ (by omega) (by omega) he)
      s t hP hQ hb' j hr
  have q3 : ¬ 3 ∣ q := by
    intro e
    exact (show q ≠ 3 by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three Fact.out).mp e).symm
  have six : Neighbor q 6 := by
    have t : q%6=0 ∨ q%6=1 ∨ q%6=2 ∨ q%6=3 ∨ q%6=4 ∨ q%6=5 := by omega
    unfold Neighbor
    rcases t with h0|h0|h0|h0|h0|h0 <;> omega
  have a := step 3 (by decide) (by decide) (by decide) (by decide)
    (by unfold Neighbor; omega) (by unfold Neighbor; omega)
  have b := step 5 (by decide) (by decide) (by decide) (by decide)
    (by unfold Neighbor; omega) six
  have c := step 7 (by decide) (by decide) (by decide) (by decide)
    six (by unfold Neighbor; omega)
  have now := neighbors11 h h8 a b
  exact ⟨a,b,c,step 11 (by decide) (by decide) (by decide) (by decide) now.1 now.2⟩

#print axioms reciprocal
#print axioms eval_primeTower
#print axioms signPow
#print axioms collapse
#print axioms ratio_order
#print axioms signed_reciprocity
#print axioms descend_square
#print axioms four_divides
#print axioms local_test
#print axioms neighbors11
#print axioms old_divisor
#print axioms four_tests

end FirstPrimes.Auxiliary

namespace FirstPrimes.Auxiliary
open Polynomial
variable {K : Type*} [Field K] {H q l L t : ℕ}

/-- Repeated factors in the index can be absorbed into the roots. -/
theorem absorb (x : K) (ht : t ≠ 0) (support : ∀ p : ℕ, p.Prime → p ∣ t → p ∣ H) :
    eval x (cyclotomic (H*t) K) = eval (x^t) (cyclotomic H K) ∧
    (H*t).totient = H.totient * t := by
  induction t using induction_on_primes generalizing x with
  | zero => contradiction
  | one => simp
  | prime_mul p a hp ih =>
    have hd := support p hp (dvd_mul_right _ _)
    have ha : a ≠ 0 := by rintro rfl; simp at ht
    have hs (r : ℕ) (hr : r.Prime) (h : r ∣ a) := support r hr (dvd_mul_of_dvd_right h _)
    have hpa := dvd_mul_of_dvd_left hd a
    obtain ⟨eq,et⟩ := ih (x^p) ha hs
    constructor
    · rw [show H*(p*a) = H*a*p by ring, ← cyclotomic_expand_eq_cyclotomic hp hpa,
        expand_eval, eq, pow_mul]
    · rw [show H*(p*a) = p*(H*a) by ring, Nat.totient_mul_of_prime_of_dvd hp hpa, et]
      ring

/-- A test with the order shortened before taking the q-power quotient. -/
theorem compressed_test [IsAlgClosed K] [Fact l.Prime] [Fact q.Prime] [CharP K l]
    (hl : l ≠ 2) (hq : q ≠ 2) (hH : 2 < H) (hd : ¬ q ∣ H) (hchar : ¬ l ∣ H)
    (ht : t ≠ 0) (support : ∀ p : ℕ, p.Prime → p ∣ t → p ∣ H)
    (s1 : ∃ D, (l-1) ∣ t*D ∧ ¬ H ∣ D ∧ Neighbor q D)
    (s2 : ∃ D, (l+1) ∣ t*D ∧ ¬ H ∣ D ∧ Neighbor q D)
    {P Q z : ℤ} {a b : K} (hP : a+b = P) (hQ : a*b = Q) (hb : b ≠ 0) (j : ℕ)
    (he : (signed q : K) * (z : K)^2 = b^(H*t*q^(j+1)).totient *
        eval (a/b) (cyclotomic (H*t*q^(j+1)) K)) :
    legendreSym q l = 1 := by
  haveI : NeZero (H : K) := ⟨fun e => hchar ((CharP.cast_eq_zero_iff K l H).mp e)⟩
  have hp : q.Prime := Fact.out
  obtain ⟨u,hu⟩ := Nat.totient_even hH
  obtain ⟨htot,v,ve⟩ := four_divides hp hq hd j hu
  have hs (p : ℕ) (pr : p.Prime) (dp : p ∣ t) :=
    dvd_mul_of_dvd_left (support p pr dp) (q^(j+1))
  obtain ⟨eq,et⟩ := absorb (a/b) ht hs
  rw [show H*t*q^(j+1) = H*q^(j+1)*t by ring, eq, et, pow_mul', htot] at he
  by_cases ha : a = 0
  · have hP' : b = (P : K) := by simpa only [ha, zero_add] using hP
    have hh : 1 < H*q^(j+1) := lt_of_lt_of_le (by omega : 1 < H)
      (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
    rw [ha, zero_div, zero_pow ht, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ hh,
      mul_one, pow_mul', hP'] at he
    apply descend_square (K:=K) hl hq (z:=z) (W:=(P^t)^(q^j*(q-1)*u))
    · rw [Int.cast_pow, Int.cast_pow, ← hP']
      exact pow_ne_zero _ (pow_ne_zero _ hb)
    · rwa [Int.cast_pow, Int.cast_pow]
  obtain ⟨D, hD, nd, sg⟩ : ∃ D, ((a/b)^t)^D = 1 ∧ ¬ H ∣ D ∧ Neighbor q D := by
    have lower (L : ℕ) (h : (a/b)^L = 1)
        (s : ∃ D, L ∣ t*D ∧ ¬ H ∣ D ∧ Neighbor q D) :
        ∃ D, ((a/b)^t)^D = 1 ∧ ¬ H ∣ D ∧ Neighbor q D := by
      obtain ⟨D,⟨r,hr⟩,hn,sg⟩ := s
      exact ⟨D,by rw [← pow_mul, hr, pow_mul, h, one_pow],hn,sg⟩
    exact (ratio_order (l:=l) hP hQ ha hb).elim (fun h => lower _ h s1) (fun h => lower _ h s2)
  rw [collapse hH hp hd nd (pow_ne_zero _ (div_ne_zero ha hb)) hD sg hu j,
    pow_mul (b^t) 2, ← mul_pow, sq (b^t), mul_assoc (b^t) (b^t) _, ← mul_pow b (a/b),
    mul_div_cancel₀ _ hb, ← mul_pow b a, mul_comm b a, hQ, ve, pow_add, ← sq (((Q : K)^t)^v)] at he
  apply descend_square (K:=K) hl hq (z:=z) (W:=(Q^t)^v)
  · rw [Int.cast_pow, Int.cast_pow, ← hQ]
    exact pow_ne_zero _ (pow_ne_zero _ (mul_ne_zero ha hb))
  · rwa [Int.cast_pow, Int.cast_pow]

#print axioms absorb
#print axioms compressed_test
end FirstPrimes.Auxiliary
