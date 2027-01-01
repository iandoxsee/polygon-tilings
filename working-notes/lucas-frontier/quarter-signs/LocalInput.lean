import LucasContact

/-!
Build Data from a local ring at a good simple contact x = g^k/ζ.
The reduced order d is constructed here, without assuming the residue
field is finite. Only the displayed hypotheses on the ring are used.
-/

open Lean.Grind LayerPrimitive
attribute [local instance] Semiring.natCast Ring.intCast
namespace LucasContact

variable {R : Type} [CommRing R] {P Q : Int} {k m ℓ n : Nat}

theorem leastPositive {f : Nat → Prop} (pos : 0 < n) (h : f n) :
    ∃ d, 0 < d ∧ f d ∧ ∀ a, 0 < a → f a → d ≤ a := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases early : ∃ a, 0 < a ∧ f a ∧ a < n
    · obtain ⟨a,ap,ha,lt⟩ := early
      exact ih a lt ap ha
    exact ⟨n,pos,h,fun a ap ha => Nat.le_of_not_gt (fun lt => early ⟨a,ap,ha,lt⟩)⟩

theorem Div.raise {π x y : R} (h : Div π (x-y)) (j : Nat) :
    Div π (x^j-y^j) := by
  obtain ⟨t,_,ht,_⟩ := powerDifference x y j
  rw [ht]
  exact h.mul _

theorem reducedOrder {π g : R} (pos : 0 < n) (h : Div π (g^n-1)) :
    ∃ d, 0 < d ∧ ∀ j : Nat, Div π (g^j-1) ↔ d ∣ j := by
  obtain ⟨d,dp,hd,least⟩ := leastPositive (f := fun a => Div π (g^a-1)) pos h
  have multiples (j : Nat) : Div π (g^(d*j)-1) := by
    have u := hd.raise j
    rwa [← powMul,onePow] at u
  refine ⟨d,dp,?_⟩
  intro j
  constructor
  · intro hj
    have rem := hj.sub ((multiples (j/d)).mul (g^(j%d)))
    have eq : g^(d*(j/d))*g^(j%d) = g^j := by
      rw [← Semiring.pow_add,Nat.div_add_mod]
    rw [show g^j-1 - (g^(d*(j/d))-1)*g^(j%d) = g^(j%d)-1 by grind] at rem
    have lt := Nat.mod_lt j dp
    apply Nat.dvd_of_mod_eq_zero
    by_cases z : j%d = 0
    · exact z
    have := least _ (Nat.pos_of_ne_zero z) rem
    omega
  · rintro ⟨q,rfl⟩
    exact multiples q

/-- v(1−x) = 1, expressed using a uniformizer. -/
def SimpleAt (v : Place R ℓ) (x : R) : Prop :=
  Div v.π (1-x) ∧ ¬Div (v.π*v.π) (1-x)

theorem fromContact (v : Place R ℓ) (hp : Prime ℓ)
    (free : ¬ℓ ∣ m) (hk : 0 < k) (hm : 0 < m)
    (goodQ : ¬(ℓ:Int) ∣ Q) (goodΔ : ¬(ℓ:Int) ∣ P^2-4*Q)
    {a b g z x : R} (rootsum : (P:R) = a+b) (rootprod : (Q:R) = a*b)
    (ratio : a = g*b) (primitive : ∀ i : Nat, z^i = 1 ↔ m ∣ i)
    (target : g^k = z*x) (contact : SimpleAt v x) :
    ∃ (d : Nat) (c : Data R P Q k m d ℓ),
       0 < d ∧ c.place = v ∧ c.g = g ∧ c.z = z := by
  have zm := (primitive m).mpr (Nat.dvd_refl _)
  have zu : ¬Div v.π z := by
    intro bad
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    rw [Semiring.pow_succ] at zm
    have h := bad.mulLeft (z^j)
    rw [zm, ← Semiring.natCast_one, v.nat] at h
    exact Nat.ne_of_gt hp.1 (Nat.eq_one_of_dvd_one h)
  obtain ⟨⟨u,hu⟩,nd⟩ := contact
  have eq : g^k-z = v.π*(z*(-u)) := by grind
  have unit : ¬Div v.π (z*(-u)) := by
    intro bad
    obtain ⟨r,hr⟩ := (v.prime _ _ bad).resolve_left zu
    exact nd ⟨-r,by grind⟩
  have h : Div v.π (g^k-z) := ⟨_,eq⟩
  have raised := h.raise m
  rw [← powMul, zm] at raised
  obtain ⟨d,dp,order⟩ := reducedOrder (Nat.mul_pos hk hm) raised
  exact ⟨d,⟨v,hp,free,goodQ,goodΔ,a,b,g,z,rootsum,rootprod,
    ratio,primitive,order,_,eq,unit⟩,dp,rfl,rfl,rfl⟩

#print axioms fromContact
end LucasContact
