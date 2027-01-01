import LucasContact
import CyclotomicOrderSieve

/-!
The prescribed root for an old contact is independent of the place.
The small-prime and old-order arguments permit repeated factors in k.
-/
open LayerPrimitive Lean.Grind CyclotomicOrderSieve
namespace LucasContact

/-- Positive inverse, allowing modulus one. -/
theorem inverse {p m : Nat} (hp : 0 < p) (hm : 0 < m) (cop : p.gcd m = 1) :
    ∃ s t : Nat, p*s = 1 + m*t ∧ s ≤ m := by
  induction p using Nat.strongRecOn generalizing m with
  | ind p ih =>
    by_cases he : p = 1
    · exact ⟨1,0,by simp [he],hm⟩
    rw [Nat.gcd_rec] at cop
    have rpos : 0 < m%p := by
      by_cases h : m%p = 0
      · simp [h,he] at cop
      omega
    obtain ⟨s,t,st,sl⟩ := ih _ (Nat.mod_lt m hp) rpos hp cop
    let w := t + (m/p)*s
    have mw : m*s = 1+p*w := by
      calc
        _ = (m%p + p*(m/p))*s := by rw [Nat.mod_add_div]
        _ = 1+p*w := by unfold w; rw [Nat.add_mul, st]; grind
    have bound := Nat.mul_le_mul_left m sl
    have wl : w ≤ m := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm p m]; omega) hp
    refine ⟨m-w,p-s,?_,Nat.sub_le _ _⟩
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm p m]
    omega

variable {R : Type} [CommRing R] {P Q : Int} {ℓ k m d : Nat}

/-- If d misses a prime p and s inverts p modulo m,
the place divides the single factor g^(k/p)-ζ^s. -/
theorem Data.prescribed (c : Data R P Q k m d ℓ) {p s t : Nat}
    (pk : p ∣ k) (loss : d ∣ (k/p)*m) (inv : p*s = 1 + m*t) :
    Div c.place.π (c.g^(k/p) - c.z^s) := by
  let y := c.g^(k/p)
  have h1 : Div c.place.π (y^m-1) := by
    unfold y
    rw [← powMul, c.reduced]
    exact loss
  have h2 : Div c.place.π (y^p-c.z) := by
    unfold y
    rw [← powMul, Nat.div_mul_cancel pk]
    obtain ⟨r,hr,_⟩ := c.simple
    exact ⟨r,hr⟩
  obtain ⟨u,_,hu,_⟩ := powerDifference (y^p) c.z s
  obtain ⟨v,_,hv,_⟩ := powerDifference (y^m) 1 t
  have h3 := h2.mul u
  have h4 := (h1.mul v).mulLeft y
  rw [← hu, ← powMul, inv, Semiring.pow_add, powMul] at h3
  rw [← hv, onePow] at h4
  have h5 := h3.sub h4
  rw [show y^1*(y^m)^t-c.z^s-y*((y^m)^t-1) = y-c.z^s by grind] at h5
  exact h5

theorem invPrime {p m : Nat} (hm : 0 < m) (hp : Prime p) (free : ¬p ∣ m) :
    ∃ s t : Nat, p*s = 1 + m*t ∧ s ≤ m := by
  have cop := (hp.2 (p.gcd m) (Nat.gcd_dvd_left _ _)).resolve_right
    (fun he => free (he ▸ Nat.gcd_dvd_right _ _))
  exact inverse (by have := hp.1; omega) hm cop

#print axioms invPrime
#print axioms Data.prescribed
end LucasContact
