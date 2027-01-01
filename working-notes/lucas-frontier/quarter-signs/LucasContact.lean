import LayerPrimitive

/-!
From a single simple contact to a primitive Lucas prime. We work in a
commutative domain with a prime element π over ℓ, e.g. the local ring at
a finite place. Only the contraction of (π) to ℤ is needed. In particular,
the implication to a witness needs no assumption on the ramification index.
-/

open LayerPrimitive Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

namespace LucasContact

variable {R : Type} [CommRing R]
variable {P Q : Int} {ℓ k m d : Nat}

theorem powMul (a : R) (i j : Nat) : a^(i*j) = (a^i)^j := by
  induction j with
  | zero => rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | succ j ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]

theorem powProd (a b : R) (j : Nat) : (a*b)^j = a^j*b^j := by
  induction j with
  | zero => simp only [Semiring.pow_zero, Semiring.mul_one]
  | succ j ih => simp only [Semiring.pow_succ, ih]; grind

/-- The recurrence in LayerPrimitive, with the denominator cleared. -/
theorem binet (a b : R) (hp : (P : R) = a+b) (hq : (Q : R) = a*b)
    (i : Nat) : (a-b) * (U P Q i : R) = a^i - b^i := by
  match i with
  | 0 => rw [U, Ring.intCast_zero, Semiring.pow_zero, Semiring.pow_zero]; grind
  | 1 => rw [U, Ring.intCast_one]; grind
  | i+2 =>
    have e := binet a b hp hq i
    have f := binet a b hp hq (i+1)
    rw [recU, Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_mul, hp, hq]
    simp only [Semiring.pow_succ] at f ⊢
    grind

/-- A divided difference, including its specialization on the diagonal.
The factor y eliminates the need for a predecessor in the exponent. -/
theorem powerDifference (x y : R) (n : Nat) :
    ∃ t u : R, x^n - y^n = (x-y)*t ∧ y*t = (n : R)*y^n + (x-y)*u := by
  induction n with
  | zero =>
    exact ⟨0, 0, by rw [Semiring.pow_zero, Semiring.pow_zero]; grind,
      by rw [Semiring.natCast_zero]; grind⟩
  | succ n ih =>
    obtain ⟨t, u, ht, hu⟩ := ih
    refine ⟨x*t + y^n, y*(u+t), ?_, ?_⟩
    · rw [Semiring.pow_succ, Semiring.pow_succ]; grind
    · rw [Semiring.pow_succ, Semiring.natCast_add, Semiring.natCast_one]; grind

def Div (π x : R) : Prop := ∃ b, x = π*b

structure Place (R : Type) [CommRing R] (ℓ : Nat) where
  π : R
  nonzero : π ≠ 0
  domain : ∀ x y : R, x*y = 0 → x = 0 ∨ y = 0
  prime : ∀ x y, Div π (x*y) → Div π x ∨ Div π y
  contraction : ∀ z : Int, Div π (z : R) ↔ (ℓ : Int) ∣ z

namespace Div

variable {π x y : R}

theorem zero (π : R) : Div π 0 := ⟨0, by grind⟩

theorem mul (h : Div π x) (y : R) : Div π (x*y) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t*y, by grind⟩

theorem mulLeft (h : Div π x) (y : R) : Div π (y*x) := by
  rw [CommSemiring.mul_comm]; exact h.mul y

theorem sub (hx : Div π x) (hy : Div π y) : Div π (x-y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u-v, by grind⟩

end Div

namespace Place

variable (v : Place R ℓ) {x y : R}

theorem cancel (h : v.π*x = v.π*y) : x = y := by
  have t := (v.domain v.π (x-y) (by grind)).resolve_left v.nonzero
  grind

theorem nat (n : Nat) : Div v.π (n : R) ↔ ℓ ∣ n := by
  simpa only [Ring.intCast_natCast, Int.ofNat_dvd] using v.contraction n

theorem power (h : ¬ Div v.π x) (n : Nat) (hp : Prime ℓ) : ¬ Div v.π (x^n) := by
  induction n with
  | zero =>
    rw [Semiring.pow_zero, ← Semiring.natCast_one, v.nat]
    exact fun bad => Nat.ne_of_gt hp.1 (Nat.eq_one_of_dvd_one bad)
  | succ n ih =>
    rw [Semiring.pow_succ]
    exact fun bad => h ((v.prime _ _ bad).resolve_left ih)

theorem factor (h : Div v.π (x-y)) (hy : y^m = 1) (free : ¬ℓ ∣ m) :
    ∃ t, x^m-1 = (x-y)*t ∧ ¬ Div v.π t := by
  obtain ⟨t,u,ht,hu⟩ := powerDifference x y m
  rw [hy] at ht hu
  refine ⟨t,ht,fun bad => free ((v.nat m).mp ?_)⟩
  have sub := (bad.mulLeft y).sub (h.mul u)
  rw [show y*t - (x-y)*u = (m:R) by grind] at sub
  exact sub

end Place

theorem onePow (n : Nat) : (1 : R)^n = 1 := by
  induction n with
  | zero => exact Semiring.pow_zero _
  | succ n ih => rw [Semiring.pow_succ, ih, Semiring.mul_one]

/-- Reduction is injective on m-th roots if ℓ does not divide m. -/
theorem Place.rigid (v : Place R ℓ) {x y : R} (hx : x^m = 1)
    (hy : y^m = 1) (free : ¬ℓ ∣ m) (h : Div v.π (x-y)) : x = y := by
  obtain ⟨t, ht, unit⟩ := v.factor h hy free
  have hz := (v.domain (x-y) t (by rw [← ht,hx]; grind)).resolve_right
    (fun h0 => unit (h0.symm ▸ Div.zero _))
  grind

/-- The local data from the good contact. In applications v(1-g^k/ζ)=1
is equivalent to v(g^k-ζ)=1 because ζ is a unit. Here the latter condition
is recorded as a factorization through a uniformizer with cofactor a unit. -/
structure Data (R : Type) [CommRing R] (P Q : Int) (k m d ℓ : Nat) where
  place : Place R ℓ
  hp : Prime ℓ
  free : ¬ℓ ∣ m
  goodQ : ¬(ℓ:Int) ∣ Q
  goodΔ : ¬(ℓ:Int) ∣ P^2-4*Q
  a : R
  b : R
  g : R
  z : R
  rootsum : (P:R) = a+b
  rootprod : (Q:R) = a*b
  ratio : a = g*b
  primitive : ∀ i : Nat, z^i = 1 ↔ m ∣ i
  reduced : ∀ i : Nat, Div place.π (g^i - 1) ↔ d ∣ i
  simple : ∃ r : R, g^k - z = place.π*r ∧ ¬ Div place.π r

namespace Data

variable (c : Data R P Q k m d ℓ)
include c

theorem unitB : ¬Div c.place.π c.b := by
  intro h
  apply c.goodQ
  rw [← c.place.contraction, c.rootprod]
  exact h.mulLeft _

theorem unitDiff : ¬Div c.place.π (c.a-c.b) := by
  intro h
  apply c.goodΔ
  rw [← c.place.contraction, Ring.intCast_sub, Ring.intCast_pow, Ring.intCast_mul,
      Ring.intCast_ofNat, c.rootsum, c.rootprod,
      show (c.a+c.b)^2-4*(c.a*c.b) = (c.a-c.b)*(c.a-c.b) by grind]
  exact h.mul _

theorem binetRatio (i : Nat) :
    (c.a-c.b)*(U P Q i : R) = (c.g^i-1)*c.b^i := by
  rw [binet c.a c.b c.rootsum c.rootprod, c.ratio, powProd]
  grind

theorem rank (i : Nat) : (ℓ:Int) ∣ U P Q i ↔ d ∣ i := by
  rw [← c.place.contraction, ← c.reduced]
  constructor
  · intro h
    have t := h.mulLeft (c.a-c.b)
    rw [c.binetRatio] at t
    exact (c.place.prime _ _ t).resolve_right (c.place.power c.unitB _ c.hp)
  · intro h
    have t := h.mul (c.b^i)
    rw [← c.binetRatio] at t
    exact (c.place.prime _ _ t).resolve_left c.unitDiff

theorem zpow : c.z^m = 1 := (c.primitive m).mpr (Nat.dvd_refl m)

theorem order (i : Nat) : d ∣ k*i ↔ m ∣ i := by
  rw [← c.reduced, powMul, ← c.primitive]
  obtain ⟨r,hr,_⟩ := c.simple
  obtain ⟨t,_,ht,_⟩ := powerDifference (c.g^k) c.z i
  have h : Div c.place.π ((c.g^k)^i-c.z^i) := ⟨r*t,by rw [ht,hr]; grind⟩
  constructor
  · intro h1
    have h2 := h1.sub h
    rw [show (c.g^k)^i-1-((c.g^k)^i-c.z^i) = c.z^i-1 by grind] at h2
    apply c.place.rigid _ (onePow m) c.free h2
    rw [← powMul, Nat.mul_comm, powMul, c.zpow, onePow]
  · intro h1
    rwa [h1] at h

/-- The power difference gives multiplicity exactly one even when d < k*m. -/
theorem exactOne : (ℓ:Int) ∣ U P Q (k*m) ∧ ¬ (ℓ:Int)^2 ∣ U P Q (k*m) := by
  refine ⟨(c.rank _).mpr ((c.order m).mpr (Nat.dvd_refl m)), ?_⟩
  obtain ⟨r,hr,hunit⟩ := c.simple
  obtain ⟨t,ht,htunit⟩ := c.place.factor (x := c.g^k) ⟨r,hr⟩ c.zpow c.free
  rintro ⟨u,hu⟩
  obtain ⟨l,hl⟩ := (c.place.contraction ℓ).mpr (Int.dvd_refl _)
  have bin := c.binetRatio (k*m)
  rw [hu, Ring.intCast_mul, Ring.intCast_pow, hl, powMul c.g, ht, hr] at bin
  have bad : Div c.place.π (r*t*c.b^(k*m)) := by
    refine ⟨(c.a-c.b)*l^2*(u:R), c.place.cancel ?_⟩
    grind
  exact hunit ((c.place.prime _ _ ((c.place.prime _ _ bad).resolve_right
    (c.place.power c.unitB _ c.hp))).resolve_right htunit)

end Data

/-- Existence of a simple local contact over ℓ of reduced order d. -/
def Contact (P Q : Int) (k m d ℓ : Nat) : Prop :=
  ∃ (A : Type) (_ : CommRing A), Nonempty (Data A P Q k m d ℓ)

namespace Contact

variable (c : Contact P Q k m d ℓ)
include c

theorem order (i : Nat) : d ∣ k*i ↔ m ∣ i := by
  obtain ⟨_,_,⟨v⟩⟩ := c
  exact v.order i

theorem rank (i : Nat) : (ℓ:Int) ∣ U P Q i ↔ d ∣ i := by
  obtain ⟨_,_,⟨v⟩⟩ := c
  exact v.rank i

theorem simple : (ℓ:Int) ∣ U P Q (k*m) ∧ ¬ (ℓ:Int)^2 ∣ U P Q (k*m) := by
  obtain ⟨_,_,⟨v⟩⟩ := c
  exact v.exactOne

omit c in
theorem witness (h : Contact P Q k m (k*m) ℓ) : HasWitness P Q (k*m) := by
  obtain ⟨_,_,⟨v⟩⟩ := h
  refine ⟨ℓ,0,v.hp,v.goodΔ,?_,by simpa [Int.pow_succ] using v.exactOne.1,v.exactOne.2⟩
  exact fun j pos lt bad => Nat.not_le.mpr lt (Nat.le_of_dvd pos ((v.rank j).mp bad))

end Contact

#print axioms Contact.order
#print axioms Contact.simple
#print axioms Contact.witness

end LucasContact
