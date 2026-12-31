import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Local bit in §3 of split-four.md. The Hilbert pairing and inter-level
norm laws are inputs. No class field theory is assumed by the Lean kernel.
Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.LocalSplit
open Finset

variable {B : Type} [CommRing B] [CharP B 2]

/-- Additive notation for a multiplicative symbol on nonzero integral elements. -/
structure Symbol (R B : Type) [CommRing R] [CommRing B] where
  bit : R → R → B
  left : ∀ {x y z}, x ≠ 0 → y ≠ 0 → z ≠ 0 →
    bit (x*y) z = bit x z + bit y z
  right : ∀ {x y z}, x ≠ 0 → y ≠ 0 → z ≠ 0 →
    bit x (y*z) = bit x y + bit x z
  stein : ∀ {x}, x ≠ 0 → 1-x ≠ 0 → bit x (1-x) = 0

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] [IsLocalRing R]

/-- In the ramified layers, 1+4x pairs trivially with units and with
twice a unit because the valuation of 2 is even. -/
structure Layer (R B : Type) [CommRing R] [CommRing B] extends Symbol R B where
  two : ¬ IsUnit (2:R)
  unram : ∀ x u, IsUnit u ∨ (∃ t : R, IsUnit t ∧ u = 2*t) → bit (1+4*x) u = 0

def admissible (y : R) := IsUnit y ∨ ∃ t : R, IsUnit t ∧ y = 2*t

omit [IsLocalRing R] in
theorem admissible.ne {y : R} (h : admissible y) : y ≠ 0 := by
  rcases h with h | ⟨t,ht,rfl⟩
  · exact h.ne_zero
  · exact mul_ne_zero two_ne_zero ht.ne_zero

namespace Layer

variable (D : Layer R B)

def L (x y : R) := D.bit (1+2*x) y

omit [CharP B 2] [IsDomain R] [CharZero R] in
include D in
theorem unit (x : R) : IsUnit (1+2*x) := by
  have z : IsUnit ((1+2*x) + (-(2*x))) := by simp
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add z with h | h
  · exact h
  · exact (D.two (isUnit_of_mul_isUnit_left (by simpa using h.neg : IsUnit (2*x)))).elim

omit [CharP B 2] in
theorem plusTwo (x a y : R) (hy : admissible y) : D.L (x+2*a) y = D.L x y := by
  obtain ⟨u, hu⟩ := D.unit x
  let z := (↑(u⁻¹) : R) * a
  have eq : 1+2*(x+2*a) = (1+2*x)*(1+4*z) := by
    have h : (1+2*x)*z = a := by rw [← hu]; simp [z, ← mul_assoc]
    calc
      _ = 1+2*x+4*a := by ring
      _ = _ := by rw [← h]; ring
  unfold L
  have nz : 1+4*z ≠ 0 := by
    rw [show (1:R)+4*z = 1+2*(2*z) by ring]
    exact (D.unit _).ne_zero
  rw [eq,D.left (D.unit _).ne_zero nz hy.ne,D.unram _ _ hy, add_zero]

omit [CharP B 2] in
theorem add (x z y : R) (hy : admissible y) : D.L (x+z) y = D.L x y + D.L z y := by
  rw [← D.plusTwo (x+z) (x*z) y hy]
  unfold L
  rw [show 1+2*(x+z+2*(x*z))=(1+2*x)*(1+2*z) by ring,
    D.left (D.unit _).ne_zero (D.unit _).ne_zero hy.ne]

theorem zero (y : R) (hy : admissible y) : D.L 0 y = 0 := by
  have h := D.add 0 0 y hy
  rwa [zero_add, CharTwo.add_self_eq_zero] at h

omit [IsDomain R] in
theorem rightSquare (x y : R) (hy : y ≠ 0) : D.L x (y^2) = 0 := by
  unfold L
  rw [sq,D.right (D.unit _).ne_zero hy hy,CharTwo.add_self_eq_zero]

omit [CharP B 2] in
theorem anti (x : R) (hx : x ≠ 0) : D.L x (-2*x) = 0 := by
  have eq : 1-(1+2*x) = -2*x := by ring
  unfold L
  rw [← eq]
  exact D.stein (D.unit _).ne_zero (by rw [eq]; exact mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hx)

theorem steinUnit (b v : R) (hb : IsUnit b) (hv : IsUnit v) (hw : IsUnit (1-v)) :
    D.L (b*(1-v)) (1-v) = D.L (b*v) v := by
  have ha : admissible (-2*b) := Or.inr ⟨-b,hb.neg,by ring⟩
  have e := D.anti (b*(1-v)) (hb.mul hw).ne_zero
  rw [← mul_assoc, L, D.right (D.unit _).ne_zero ha.ne hw.ne_zero, ← L, ← L] at e
  have f := D.anti (b*v) (hb.mul hv).ne_zero
  rw [← mul_assoc, L, D.right (D.unit _).ne_zero ha.ne hv.ne_zero, ← L, ← L] at f
  have g := D.add (b*(1-v)) (b*v) (-2*b) ha
  rw [show b*(1-v)+b*v=b by ring, D.anti b hb.ne_zero] at g
  exact add_left_cancel (show D.L (b*(1-v)) (-2*b) + _ =
    D.L (b*(1-v)) (-2*b) + _ by
      have z := congrArg (fun u => u + D.L (b*v) v) g
      dsimp only at z
      rw [zero_add, add_assoc, f, add_zero] at z
      rw [e, z, CharTwo.add_self_eq_zero])

/-- (3), with denominators cleared. No unit restriction on b. -/
theorem steinAll (b v : R) (hv : IsUnit v) (hw : IsUnit (1-v)) :
    D.L (b*(1-v)) (1-v) = D.L (b*v) v := by
  by_cases hb : IsUnit b
  · exact D.steinUnit b v hb hv hw
  have hu : IsUnit (1-b) := by
    have z : IsUnit (b + (1-b)) := by simp
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add z).resolve_left hb
  have step (x y : R) (hy : IsUnit y) :
      D.L (b*x) y = D.L (1*x) y + D.L ((-(1-b))*x) y := by
    rw [← D.add _ _ _ (Or.inl hy), show 1*x + (-(1-b))*x = b*x by ring]
  rw [step _ _ hw, step _ _ hv, D.steinUnit 1 v isUnit_one hv hw,
    D.steinUnit _ _ hu.neg hv hw]
end Layer

/-- Coefficients in the unramified base. A lift of each nonzero residue is
a square unit (e.g. the Teichmüller lift). -/
structure Coeff (A k B : Type) [CommRing A] [Field k] [CommRing B] where
  res : A →+* k
  lift : k → A
  lift_zero : lift 0 = 0
  reduce : ∀ b, res (lift b) = b
  odd_order : ∀ b, b ≠ 0 → ∃ m : ℕ, lift b ^ (2*m+1) = 1
  tr : k →+ B
  tr_sq : ∀ b, tr (b^2) = tr b

/-- A root of unity of odd order is a square unit. -/
theorem oddSquare {A : Type} [CommRing A] {y : A} {m : ℕ} (hy : y^(2*m+1) = 1) :
    IsUnit y ∧ y = (y^(m+1))^2 := by
  constructor
  · apply isUnit_of_mul_isUnit_right (x := y^(2*m))
    rw [← pow_succ,hy]
    exact isUnit_one
  · rw [← pow_mul, show (m+1)*2=2*m+1+1 by omega, pow_succ, hy, one_mul]

omit [CharP B 2] in
theorem Coeff.square {A k : Type} [CommRing A] [Field k] (C : Coeff A k B)
    (b : k) (hb : b ≠ 0) : ∃ a : A, IsUnit a ∧ C.lift b = a^2 := by
  obtain ⟨m,hm⟩ := C.odd_order b hb
  exact ⟨_,(oddSquare hm).1.pow _,(oddSquare hm).2⟩

/-- Layer zero is the field containing i, above the unramified base A.
The three symbol identities with norms are restricted instances of the
projection formula. The last input is the unramified quadratic bit,
tested on an element of odd valuation in A. -/
structure Tower (A k B : Type) [CommRing A] [Field k] [CommRing B]
    (O : ℕ → Type) [∀ n, CommRing (O n)] extends Coeff A k B where
  base : Symbol A B
  pair : ∀ n, Layer (O n) B
  inc : A →+* O 0
  up : ∀ n, O n →+* O (n+1)
  S : ∀ n, O n
  unit : ∀ n, IsUnit (S n)
  imag : S 0 ^ 2 = -1
  step : ∀ n, up n (S n) = S (n+1)^2
  normS : ∀ n x, IsUnit x →
    (pair (n+1)).bit (up n x) (S (n+1)) = (pair n).bit x (-S n)
  normI : ∀ x, IsUnit (inc x) → (pair 0).bit (inc x) (S 0) = base.bit x 1
  normDown : ∀ (x y b : A) (t : O 0), t = 1 + inc b * S 0 → IsUnit t → IsUnit y →
    t * (2-t) = inc x →
    (pair 0).bit t (inc (-2*y)) = base.bit x (-2*y)
  unramBit : ∀ x y : A, IsUnit y → base.bit (1+4*x) (-2*y) = tr (res x)

namespace Tower

variable {A k : Type} [CommRing A] [Field k] {O : ℕ → Type}
    [∀ n, CommRing (O n)] [∀ n, IsDomain (O n)] [∀ n, CharZero (O n)]
    [∀ n, IsLocalRing (O n)] (T : Tower A k B O)

def embedding : ∀ n, A →+* O n
  | 0 => T.inc
  | n+1 => (T.up n).comp (embedding n)

omit [∀ n, IsLocalRing (O n)] [∀ n, IsDomain (O n)] [∀ n, CharZero (O n)] [CharP B 2] in
include T in
theorem minus_square (n : ℕ) : ∃ y : O n, y^2 = -1 := by
  induction n with
  | zero => exact ⟨_, T.imag⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨T.up n y, by rw [← map_pow,hy,map_neg,map_one]⟩

omit [∀ n, IsLocalRing (O n)] [∀ n, IsDomain (O n)] [∀ n, CharZero (O n)] [CharP B 2] in
include T in
theorem neg_two_square (n : ℕ) : ∃ y : O (n+1), y^2 = -2 := by
  induction n with
  | zero =>
    let s := T.S 1
    have h : (s^2)^2 = -1 := by
      change (T.S (0+1)^2)^2 = _
      rw [← T.step, ← map_pow, T.imag, map_neg, map_one]
    exact ⟨s+s^3, by
      calc
        _ = s^2 * (1+(s^2)^2) + 2*(s^2)^2 := by ring
        _ = _ := by rw [h]; ring⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    exact ⟨T.up (n+1) y, by rw [← map_pow,hy,map_neg,map_ofNat]⟩


omit [∀ (n : ℕ), IsDomain (O n)] in
theorem baseZero (b : k) :
    (T.pair 0).L (T.inc (T.lift b)) (T.S 0) = 0 := by
  let z := 1 + 2*T.lift b
  have h : T.inc z = 1 + 2*T.inc (T.lift b) := by simp [z,map_ofNat]
  have u : IsUnit (T.inc z) := by rw [h]; exact (T.pair 0).unit _
  have nz : z ≠ 0 := by
    intro he
    exact u.ne_zero (by rw [he,map_zero])
  have o : (1:A) ≠ 0 := by
    intro he
    have := congrArg T.inc he
    rw [map_one,map_zero] at this
    exact one_ne_zero this
  have h0 := T.base.right nz o o
  rw [one_mul,CharTwo.add_self_eq_zero] at h0
  unfold Layer.L
  rw [← h,T.normI z u,h0]

theorem baseOne (b : k) :
    (T.pair 0).L (T.inc (T.lift b)*T.S 0) (T.S 0) = T.tr b := by
  by_cases hb : b = 0
  · rw [hb,T.lift_zero,map_zero,zero_mul,map_zero,
      (T.pair 0).zero _ (Or.inl (T.unit _))]
  obtain ⟨a,ha,he⟩ := T.square b hb
  have u : IsUnit (T.lift b) := by rw [he]; exact ha.pow 2
  let x := T.inc (T.lift b)*T.S 0
  have nz : x ≠ 0 := ((u.map T.inc).mul (T.unit _)).ne_zero
  have ht := (T.pair 0).anti x nz
  have hm : -2*x = T.inc (-2*T.lift b)*T.S 0 := by simp [x,map_ofNat, mul_assoc]
  rw [hm, Layer.L, (T.pair 0).right ((T.pair 0).unit x).ne_zero
    (by rw [map_mul,map_neg,map_ofNat]
        exact mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (u.map T.inc).ne_zero)
    (T.unit 0).ne_zero] at ht
  have hnorm : (1+2*x)*(2-(1+2*x))=T.inc (1+4*(T.lift b)^2) := by
    calc
      _ = 1-4*(T.inc (T.lift b))^2*(T.S 0)^2 := by unfold x; ring
      _ = _ := by rw [T.imag,map_add,map_one,map_mul,map_ofNat,map_pow]; ring
  rw [T.normDown _ _ (2*T.lift b) _ (by simp [x,map_ofNat,mul_assoc])
      ((T.pair 0).unit x) u hnorm, T.unramBit _ _ u, map_pow,T.reduce,T.tr_sq] at ht
  exact add_left_cancel (ht.trans (CharTwo.add_self_eq_zero _).symm)

omit [∀ (n : ℕ), IsDomain (O n)] in
theorem descend (n : ℕ) (x : O n) :
    (T.pair (n+1)).L (T.up n x) (T.S (n+1)) = (T.pair n).L x (T.S n) := by
  obtain ⟨y,hy⟩ := T.minus_square n
  have hn : (-1:O n) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have nz : y ≠ 0 := by intro h; rw [h,zero_pow (by decide : 2 ≠ 0)] at hy; exact hn hy.symm
  have sq := (T.pair n).rightSquare x y nz
  rw [hy] at sq
  unfold Layer.L at *
  rw [show 1+2*T.up n x=T.up n (1+2*x) by simp [map_ofNat], T.normS n _ ((T.pair n).unit x),
    ← neg_one_mul (T.S n), (T.pair n).right ((T.pair n).unit x).ne_zero hn
      (T.unit n).ne_zero,sq,zero_add]

theorem oddZero (n i : ℕ) (b : k) :
    (T.pair (n+1)).L (T.embedding (n+1) (T.lift b)*T.S (n+1)^(2*i+1)) (T.S (n+1)) = 0 := by
  by_cases hb : b = 0
  · rw [hb,T.lift_zero,map_zero,zero_mul,(T.pair _).zero _ (Or.inl (T.unit _))]
  obtain ⟨a,ha,he⟩ := T.square b hb
  obtain ⟨y,hy⟩ := T.neg_two_square n
  let s := T.S (n+1)
  let x := T.embedding (n+1) (T.lift b) * s ^ (2*i+1)
  let z := y*T.embedding (n+1) a*s^i
  have xu : IsUnit x := by
    unfold x; rw [he,map_pow]
    exact ((ha.map _).pow 2).mul ((T.unit _).pow _)
  have hz : -2*x = z^2*s := by
    unfold z x
    rw [he,map_pow, mul_pow, mul_pow, hy]; ring
  have zz : z^2 ≠ 0 := by
    intro h
    exact mul_ne_zero (neg_ne_zero.mpr two_ne_zero) xu.ne_zero
      (hz.trans (by rw [h,zero_mul]))
  have h := (T.pair (n+1)).anti x xu.ne_zero
  have sq := (T.pair (n+1)).rightSquare x z
    (by intro h; exact zz (by rw [h,zero_pow (by decide : 2 ≠ 0)]))
  unfold Layer.L at h sq
  rw [hz, (T.pair (n+1)).right ((T.pair _).unit x).ne_zero zz
    (T.unit (n+1)).ne_zero,sq,zero_add] at h
  exact h

/-- On the monomial basis only the middle position contributes. Layer n
has e = 2^(n+1) and a root S of order 2e. -/
theorem monomial (n j : ℕ) (b : k) (hj : j < 2^(n+1)) :
    (T.pair n).L (T.embedding n (T.lift b)*T.S n^j) (T.S n) =
      if j = 2^n then T.tr b else 0 := by
  induction n generalizing j with
  | zero =>
    have h : j=0 ∨ j=1 := by omega
    rcases h with rfl | rfl
    · simpa [embedding] using T.baseZero b
    · simpa [embedding] using T.baseOne b
  | succ n ih =>
    rw [pow_succ _ (n+1)] at hj
    rcases Nat.even_or_odd j with ⟨i,hi⟩ | ⟨i,hi⟩
    · rw [hi,show i+i=2*i by omega, pow_mul, ← T.step, embedding,
        RingHom.comp_apply, ← map_pow, ← map_mul,T.descend, ih _ (by omega)]
      rw [pow_succ _ n,if_congr (by omega : i=2^n ↔ 2*i=2^n*2) rfl rfl]
    · rw [hi,T.oddZero,pow_succ _ n,if_neg (by omega)]

theorem onSum (n : ℕ) (s : Finset ℕ) (x : ℕ → O n) :
    (T.pair n).L (∑ j ∈ s, x j) (T.S n) = ∑ j ∈ s, (T.pair n).L (x j) (T.S n) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,(T.pair n).zero _ (Or.inl (T.unit n))]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,(T.pair n).add _ _ _ (Or.inl (T.unit n)),ih]

/-- Coefficient formula (4), for any presentation modulo two. -/
theorem coeffBit (n : ℕ) (x : O n) (b : ℕ → k)
    (expansion : ∃ z, x = (∑ j ∈ range (2^(n+1)),
      T.embedding n (T.lift (b j))*T.S n^j) + 2*z) :
    (T.pair n).L x (T.S n) = T.tr (b (2^n)) := by
  obtain ⟨z,rfl⟩ := expansion
  rw [(T.pair n).plusTwo _ _ _ (Or.inl (T.unit n)), T.onSum]
  have hp : 0 < 2^n := by positivity
  have hh : 2^n ∈ range (2^(n+1)) := by rw [mem_range,pow_succ]; omega
  rw [sum_eq_single_of_mem _ hh,T.monomial _ _ _ (mem_range.mp hh), if_pos rfl]
  intro j hj hne
  rw [T.monomial _ _ _ (mem_range.mp hj),if_neg hne]

end Tower

namespace Layer
variable (D : Layer R B)

omit [IsDomain R] in
theorem rmSquare (x s t : R) (hs : IsUnit s) (ht : IsUnit t) :
    D.L x (s*t^2) = D.L x s := by
  have h := D.rightSquare x t ht.ne_zero
  unfold L at *
  rw [D.right (D.unit _).ne_zero hs.ne_zero (ht.pow 2).ne_zero,h,add_zero]

/-- Binomial calculation for the test unit in §3. The rᵢ are square
roots of odd-order units. The bᵢ express divisions by 1−vᵢ. -/
theorem compare (x S V v₁ v₂ b₁ b₂ r r₁ r₂ : R)
    (hu : IsUnit S) (hV : IsUnit V) (hr : IsUnit r) (h₁ : IsUnit r₁) (h₂ : IsUnit r₂)
    (a₁ : v₁ = S * r₁^2) (a₂ : v₂ = S * r₂^2)
    (w₁ : IsUnit (1-v₁)) (w₂ : IsUnit (1-v₂))
    (eq : V*(1-v₁) = (1-v₂)*r^2)
    (e₁ : b₁*(1-v₁) = x) (e₂ : b₂*(1-v₂) = x) :
    D.L x V = D.L (b₁*v₁+b₂*v₂) S := by
  have t₁ := D.steinAll b₁ v₁ (by rw [a₁]; exact hu.mul (h₁.pow 2)) w₁
  have t₂ := D.steinAll b₂ v₂ (by rw [a₂]; exact hu.mul (h₂.pow 2)) w₂
  rw [e₁,a₁,D.rmSquare _ _ _ hu h₁] at t₁
  rw [e₂,a₂,D.rmSquare _ _ _ hu h₂] at t₂
  rw [← a₁] at t₁
  rw [← a₂] at t₂
  have rel : D.L x V + D.L x (1-v₁) = D.L x (1-v₂) := by
    rw [L,L,← D.right (D.unit _).ne_zero hV.ne_zero w₁.ne_zero,eq,← L,
      D.rmSquare _ _ _ w₂ hr]
  rw [t₁,t₂] at rel
  rw [D.add _ _ _ (Or.inl hu),← rel,add_comm (D.L x V),CharTwo.add_cancel_left]
end Layer

namespace Tower
variable {A k : Type} [CommRing A] [Field k] {O : ℕ → Type}
    [∀ n, CommRing (O n)] [∀ n, IsDomain (O n)] [∀ n, CharZero (O n)]
    [∀ n, IsLocalRing (O n)] (T : Tower A k B O)

/-- Formula (5) for the quotient of two binomials, given the expansion
of x(v₁/(1−v₁)+v₂/(1−v₂)) modulo two. -/
theorem testBit (n : ℕ) (x V v₁ v₂ b₁ b₂ r r₁ r₂ : O n)
    (hV : IsUnit V) (hr : IsUnit r) (h₁ : IsUnit r₁) (h₂ : IsUnit r₂)
    (a₁ : v₁ = T.S n * r₁^2) (a₂ : v₂ = T.S n * r₂^2)
    (w₁ : IsUnit (1-v₁)) (w₂ : IsUnit (1-v₂))
    (eq : V*(1-v₁) = (1-v₂)*r^2)
    (e₁ : b₁*(1-v₁) = x) (e₂ : b₂*(1-v₂) = x)
    (b : ℕ → k) (expansion : ∃ z, b₁*v₁+b₂*v₂ =
      (∑ j ∈ range (2^(n+1)), T.embedding n (T.lift (b j))*T.S n^j) + 2*z) :
    (T.pair n).bit (1+2*x) V = T.tr (b (2^n)) :=
  ((T.pair n).compare _ _ _ _ _ _ _ _ _ _ (T.unit n) hV hr h₁ h₂
    a₁ a₂ w₁ w₂ eq e₁ e₂).trans (T.coeffBit n _ b expansion)

/-- In particular V = t^j (1−St²)/(1−St) for an odd order root t.
The integer j representing −1/2 is one permitted choice. The two
division equations are exact equations in the ring of integers. -/
theorem quotientBit (n m j : ℕ) (x t V b₁ b₂ : O n) (ht : t^(2*m+1) = 1)
    (hV : IsUnit V) (w₁ : IsUnit (1-T.S n*t)) (w₂ : IsUnit (1-T.S n*t^2))
    (eq : V*(1-T.S n*t) = t^j*(1-T.S n*t^2))
    (e₁ : b₁*(1-T.S n*t) = x) (e₂ : b₂*(1-T.S n*t^2) = x)
    (b : ℕ → k) (expansion : ∃ z, b₁*(T.S n*t)+b₂*(T.S n*t^2) =
      (∑ i ∈ range (2^(n+1)), T.embedding n (T.lift (b i))*T.S n^i) + 2*z) :
    (T.pair n).bit (1+2*x) V = T.tr (b (2^n)) := by
  obtain ⟨hu,hs⟩ := oddSquare ht
  have he : t^j = ((t^(m+1))^j)^2 := by
    rw [← pow_mul, mul_comm j, pow_mul, ← hs]
  exact T.testBit n x V _ _ b₁ b₂ _ _ _ hV ((hu.pow (m+1)).pow j)
    (hu.pow (m+1)) hu (congrArg (T.S n * ·) hs) rfl w₁ w₂
    (by rw [eq,he,mul_comm]) e₁ e₂ b expansion

end Tower

#print axioms Layer.plusTwo
#print axioms Layer.add
#print axioms Layer.steinAll
#print axioms Layer.compare
#print axioms Tower.baseOne
#print axioms Tower.oddZero
#print axioms Tower.descend
#print axioms Tower.monomial
#print axioms Tower.coeffBit
#print axioms Tower.testBit
#print axioms Tower.quotientBit

end FirstPrimes.LocalSplit
