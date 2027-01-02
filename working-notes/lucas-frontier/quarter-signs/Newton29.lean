import Rigidity29

namespace Granville.Rigidity29
open LayerPrimitive Audit27 Audit28 ExceptionAudit

variable {P Q x : ℤ} {n m : ℕ}

def slope (n : ℕ) (x : ℤ) := (n:ℤ) * U 1 x (n-1)
def correction (n : ℕ) (x : ℤ) := (1-4*x) * U 1 x n

lemma P_unit (hp : Admissible P Q) (hn : 12<n)
    (md : m ∣ payload P Q n) : IsCoprime (m:ℤ) P := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  apply Nat.coprime_of_dvd
  intro p pr pm
  exact mt cast_dvd.mp (off_P hp hn (Nat.prime_def.mp pr) (dvd_trans pm md))

lemma normal (P x : ℤ) (j : ℕ) :
    U P (x*P^2) (j+1) = P^j * U 1 x (j+1) := by
  simpa only [one_mul] using Audit28.scale 1 x P j

lemma slope_unit (hp : Admissible P Q) (hn : 12<n)
    (md : m ∣ payload P Q n) (base : (m:ℤ) ∣ Q-x*P^2) :
    IsCoprime (m:ℤ) (slope n x) := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  apply Nat.coprime_of_dvd
  intro p pr pm hit
  have pos : 0<n := by omega
  have r : LayerPrimitive.Prime p := Nat.prime_def.mp pr
  have h := dvd_trans pm md
  obtain ⟨A,C,la,e⟩ := actual P Q pos (hp.2.2.2.2 _ pos)
  have no := clean_off hp hn la r (by rw [e];exact h)
  have law := (prime_profile hp hn r h).2.1
  have step : (p:ℤ) ∣ Q-x*P^2 := dvd_trans (Int.natCast_dvd_natCast.mpr pm) base
  rcases r.zsplit (cast_dvd.mp hit) with bad|bad
  · exact no (Int.natCast_dvd_natCast.mp bad)
  have prev : (p:ℤ) ∣ U P (x*P^2) (n-1) := by
    obtain ⟨j,ej⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n-1≠0)
    rw [ej,normal]
    rw [ej] at bad
    exact dvd_mul_of_dvd_right bad _
  have exactHit : (p:ℤ) ∣ U P Q (n-1) := by
    simpa using dvd_add (congr_Q P _ _ step (n-1)) prev
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((law _).mp exactHit)

set_option maxHeartbeats 1000000 in
private lemma expansion (P Q x : ℤ) (j : ℕ) :
    ∃ E : ℤ, P^(j+1)*(slope (j+2) x*(x*P^2-Q)-P^2*correction (j+2) x) =
    (4*(x*P^2)-P^2)*U P Q (j+2) -
    2*((j:ℤ)+1)*(Q-x*P^2)*U P (x*P^2) (j+2) + (Q-x*P^2)^2 * E := by
  obtain ⟨E,h⟩ := taylor_Q P (x*P^2) (Q-x*P^2) (j+1)
  refine ⟨E,?_⟩
  rw [add_sub_cancel,normal P x (j+1),normal P x j] at h
  rw [slope,correction,show j+2-1=j+1 by omega,normal P x (j+1)]
  push_cast at h ⊢
  linear_combination h

/-- The Newton equation for the actual coefficient. Both inputs to the
    update depend only on the local label x and the index. -/
lemma newton_equation (hp : Admissible P Q) (hn : 12<n)
    (deep : m^2 ∣ payload P Q n) (base : (m:ℤ) ∣ Q-x*P^2) :
    (m:ℤ)^2 ∣ slope n x*(x*P^2-Q) - P^2*correction n x := by
  have md := dvd_trans (dvd_pow_self _ (by decide : 2≠0)) deep
  have orig : (m:ℤ)^2 ∣ U P Q n := intpow.mp (dvd_trans deep (payload_div (by omega)))
  have prev : (m:ℤ) ∣ U P (x*P^2) n := by
    simpa using dvd_sub (dvd_trans (dvd_pow_self _ (by decide : 2≠0)) orig)
      (congr_Q P _ _ base n)
  have unit := P_unit hp hn md
  obtain ⟨j,e⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
  subst n
  obtain ⟨E,eq⟩ := expansion P Q x j
  apply (unit.pow_left (m:=2) |>.pow_right (n:=j+1)).dvd_of_dvd_mul_left
  rw [eq]
  refine dvd_add (dvd_sub (dvd_mul_of_dvd_right orig _) ?_)
    (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd base 2) _)
  rw [mul_assoc,sq]
  exact dvd_mul_of_dvd_right (mul_dvd_mul base prev) _


/-- A label update to twice the previous precision. -/
def Update (n m : ℕ) (x z : ℤ) : Prop :=
  (m:ℤ)^2 ∣ slope n x * (x-z) - correction n x

lemma update_exists (hp : Admissible P Q) (hn : 12<n)
    (md : m ∣ payload P Q n) (base : (m:ℤ) ∣ Q-x*P^2) :
    ∃ z : ℤ, Update n m x z := by
  obtain ⟨a,b,e⟩ := (slope_unit hp hn md base).pow_left (m:=2)
  refine ⟨x-b*correction n x,-a*correction n x,?_⟩
  linear_combination correction n x * e

theorem update_iff (hp : Admissible P Q) (hn : 12<n)
    (deep : m^2 ∣ payload P Q n) (base : (m:ℤ) ∣ Q-x*P^2) (z : ℤ) :
    Update n m x z ↔ (m:ℤ)^2 ∣ Q-z*P^2 := by
  have md := dvd_trans (dvd_pow_self _ (by decide : 2≠0)) deep
  have eq := newton_equation hp hn deep base
  have pu := (P_unit hp hn md).pow (m:=2) (n:=2)
  have du := (slope_unit hp hn md base).pow_left (m:=2)
  have id : P^2*(slope n x*(x-z) - correction n x) =
      slope n x*(x*P^2-Q) - P^2*correction n x + slope n x*(Q-z*P^2) := by ring
  constructor
  · intro h
    have t := dvd_mul_of_dvd_right h (P^2)
    rw [id] at t
    apply du.dvd_of_dvd_mul_left
    simpa using dvd_sub t eq
  intro h
  apply pu.dvd_of_dvd_mul_left
  rw [id]
  exact dvd_add eq (dvd_mul_of_dvd_right h _)

#print axioms newton_equation
#print axioms update_exists
#print axioms update_iff

lemma update_unique (hp : Admissible P Q) (hn : 12<n)
    (md : m ∣ payload P Q n) (base : (m:ℤ) ∣ Q-x*P^2)
    {z w : ℤ} (a : Update n m x z) (b : Update n m x w) :
    (m:ℤ)^2 ∣ z-w := by
  apply ((slope_unit hp hn md base).pow_left (m:=2)).dvd_of_dvd_mul_left
  convert dvd_sub b a using 1
  ring

lemma inverse_update (hp : Admissible P Q) (hn : 12<n)
    (full : payload P Q n = m^2) (base : (m:ℤ) ∣ Q-x*P^2) {z : ℤ}
    (step : Update n m x z) (α : ℤ) :
    (m:ℤ)^2 ∣ 1-α*z ↔ ∃ k : ℤ, P^2=α*Q + payload P Q n*k := by
  have dd : m^2 ∣ payload P Q n := dvd_of_eq full.symm
  have h := (update_iff hp hn dd base z).mp step
  have u := (P_unit hp hn (dvd_trans (dvd_pow_self _ (by decide : 2≠0)) dd)).pow
    (m:=2) (n:=2)
  have e : P^2-α*Q=P^2*(1-α*z)-α*(Q-z*P^2) := by ring
  rw [full,Nat.cast_pow]
  constructor
  · intro a
    have d : (m:ℤ)^2 ∣ P^2-α*Q := by
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right h _)
    obtain ⟨k,hk⟩ := d
    exact ⟨k,by linear_combination hk⟩
  rintro ⟨k,hk⟩
  apply u.dvd_of_dvd_mul_left
  have d : (m:ℤ)^2 ∣ P^2-α*Q := ⟨k,by linear_combination hk⟩
  rw [e] at d
  simpa using dvd_add d (dvd_mul_of_dvd_right h α)

/-- Even a competitor which is not a Lucas point must have a large error
    or a large denominator in the shifted coordinate. -/
lemma linear_gap {α k : ℤ} (hp : Admissible P Q) (hn : 30<n)
    (h : Close P Q n ζ) (e : P^2=α*Q+payload P Q n*k)
    (u v : ℤ) (ne : k*v ≠ u*Q)
    (small : 2^(n+1)*|(v:ℝ)| < B P Q ^ depth n) :
    (1:ℝ)/2 < |(u:ℝ)-shifted α (payload P Q n) ζ * (v:ℝ)| * |(Q:ℝ)| := by
  let ξ := shifted α (payload P Q n) ζ
  have err := reduced_error hp hn h e
  have hpos : 0<B P Q := lt_of_lt_of_le zero_lt_one (B_ge hp)
  have a := mul_le_mul_of_nonneg_right err (abs_nonneg (v:ℝ))
  have b : |(k:ℝ)-ξ*Q| * |(v:ℝ)| < 1 / 2 := by
    apply (mul_lt_mul_iff_left₀ (pow_pos hpos (depth n))).mp
    rw [mul_right_comm]
    apply a.trans_lt
    rw [pow_succ] at small
    linarith
  have d : (1:ℝ) ≤ |(k:ℝ)*v-u*Q| := by
    have w : 1 ≤ (k*v-u*Q).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)
    have t : (1:ℝ) ≤ ((k*v-u*Q).natAbs:ℝ) := by exact_mod_cast w
    rw [Nat.cast_natAbs,Int.cast_abs] at t
    push_cast at t
    exact t
  rw [show (k:ℝ)*v-u*Q = (k-ξ*Q)*v-(u-ξ*v)*Q by ring] at d
  have g := d.trans (abs_sub _ _)
  rw [abs_mul,abs_mul] at g
  change (1:ℝ)/2 < |(u:ℝ)-ξ*(v:ℝ)| * |(Q:ℝ)|
  linarith

/-- Every single failure has a half-depth label, one Newton update to the
    full square, and a highly isolated approximation on a real branch. -/
theorem single_failure (hp : Admissible P Q) (hn : 30<n) (fail : ¬HasWitness P Q n) :
    ∃ (m : ℕ) (x z α k : ℤ) (ζ : ℂ), 0 < m ∧ payload P Q n = m^2 ∧
      (m:ℤ) ∣ Q-x*P^2 ∧ Update n m x z ∧ (m:ℤ)^2 ∣ 1-α*z ∧
      P^2 = α*Q + (m:ℤ)^2*k ∧ IsCoprime k Q ∧ ζ ∈ primitiveRoots n ℂ ∧
      |(k:ℝ)-shifted α (m^2) ζ * (Q:ℝ)| * B P Q^depth n ≤ 2^n ∧
      (2^(n+1) < B P Q^(depth n-1) →
        |shifted α (m^2) ζ - (k:ℝ)/Q| < 1/(2*|(Q:ℝ)|^2)) ∧
      ∀ u v : ℤ, k*v ≠ u*Q → 2^(n+1)*|(v:ℝ)| < B P Q^depth n →
        (1:ℝ)/2 < |(u:ℝ)-shifted α (m^2) ζ * (v:ℝ)| * |(Q:ℝ)| := by
  have h : 12<n := by omega
  have sqr : Square (payload P Q n) := by
    by_contra bad
    exact fail ((clean_iff hp h).mpr bad)
  obtain ⟨m,full⟩ := sqr
  rw [← sq] at full
  have md : m ∣ payload P Q n := by rw [full];exact dvd_pow_self _ (by decide)
  obtain ⟨a,b,w⟩ := (P_unit hp h md).pow_right (n:=2)
  let x := b*Q
  have base : (m:ℤ) ∣ Q-x*P^2 := by
    refine ⟨a*Q,?_⟩
    unfold x
    linear_combination -Q*w
  obtain ⟨z,step⟩ := update_exists hp h md base
  obtain ⟨α,k,e,cp⟩ := coefficient_lift hp hn
  obtain ⟨ζ,c⟩ := close_exists hp hn
  have inv := (inverse_update hp h full base step α).mpr ⟨k,e⟩
  refine ⟨m,x,z,α,k,ζ,Nat.pos_of_dvd_of_pos md (payload_positive hp hn),
    full,base,step,inv,?_,cp,c.1,?_,?_,?_⟩
  · simpa only [full,Nat.cast_pow] using e
  · rw [← full]
    exact reduced_error hp hn c e
  · rw [← full]
    exact legendre hp hn c e
  rw [← full]
  exact linear_gap hp hn c e

#print axioms update_unique
#print axioms inverse_update
#print axioms linear_gap
#print axioms single_failure
end Granville.Rigidity29

