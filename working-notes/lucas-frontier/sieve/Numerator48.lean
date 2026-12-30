import FirstPrimes.FibSampling

/-! The reduced-numerator invariant in forty-eight.md.
The inputs are the congruence and the exponent update supplied by
multiplication on the elliptic curve. -/
namespace Numerator48

def Good (u : ℤ) (e : ℕ) := (3:ℤ)^(2*e) ∣ u^2-1

private theorem strip (y : ℤ) (unit : ¬ (3:ℤ) ∣ y) (k : ℕ) (x : ℤ) :
    (3:ℤ)^k ∣ x*y ↔ (3:ℤ)^k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    refine ⟨fun h => ?_, fun h => dvd_mul_of_dvd_left h _⟩
    have d : (3:ℤ) ∣ x*y := (dvd_mul_right _ _).trans h
    have hx : (3:ℤ) ∣ x := by
      have h1 : (3:ℤ) ∣ y-1 ∨ (3:ℤ) ∣ y+1 := by omega
      rcases h1 with he|he
      · have := dvd_mul_of_dvd_right he x
        rw [mul_sub,mul_one] at this
        omega
      · have := dvd_mul_of_dvd_right he x
        rw [mul_add,mul_one] at this
        omega
    obtain ⟨z,rfl⟩ := hx
    rw [mul_assoc,Int.mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0)] at h
    exact mul_dvd_mul_left 3 ((ih z).mp h)

private theorem geometric (x : ℤ) (hx : (3:ℤ) ∣ x-1) (n : ℕ) :
    ∃ y : ℤ, x^n-1=(x-1)*y ∧ (3:ℤ) ∣ y-n := by
  induction n with
  | zero => exact ⟨0,by simp, by simp⟩
  | succ n ih =>
    obtain ⟨y,e,h⟩ := ih
    refine ⟨x*y+1,?_,?_⟩
    · rw [pow_succ]
      rw [show x^n = (x-1)*y + 1 by omega]; ring
    have := dvd_mul_of_dvd_left hx y
    rw [sub_mul,one_mul] at this
    push_cast
    omega

private theorem cube (x : ℤ) (hx : (3:ℤ) ∣ x-1) (k : ℕ) :
    (3:ℤ)^(k+1) ∣ x^3-1 ↔ (3:ℤ)^k ∣ x-1 := by
  obtain ⟨a,ha⟩ := hx
  have t : x = 3*a+1 := by omega
  have h : x^3-1 = 3*((x-1)*(3*a^2+3*a+1)) := by rw [t]; ring
  rw [h,pow_succ',Int.mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0)]
  exact strip _ (by omega) _ _

private theorem lift (u : ℤ) (hu : ¬ (3:ℤ) ∣ u) :
    (3:ℤ) ∣ u^2-1 := by
  have h : (3:ℤ) ∣ u-1 ∨ (3:ℤ) ∣ u+1 := by omega
  rw [show u^2-1=(u-1)*(u+1) by ring]
  exact h.elim (fun d => dvd_mul_of_dvd_left d _) (fun d => dvd_mul_of_dvd_right d _)

/-- A multiplier prime to three, or the multiplier three. -/
theorem invariant {u v : ℤ} {m e f : ℕ} (pos : 0 < e) (hu : ¬ (3:ℤ) ∣ u)
    (step : (¬ 3 ∣ m ∧ f=e) ∨ (m=3 ∧ f=e+1))
    (num : v ≡ u^(m^2) [ZMOD (3:ℤ)^(4*e)]) :
    Good v f ↔ Good u e := by
  have t : 2*f ≤ 4*e := by rcases step with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega
  have d := Int.modEq_iff_dvd.mp ((num.pow 2).of_dvd (pow_dvd_pow (3:ℤ) t))
  have h : (u^(m^2))^2 = (u^2)^(m^2) := by rw [← pow_mul,← pow_mul,mul_comm]
  rw [h] at d
  unfold Good
  have e1 : (3:ℤ)^(2*f) ∣ v^2-1 ↔ (3:ℤ)^(2*f) ∣ (u^2)^(m^2)-1 := by
    constructor
    · intro a
      simpa only [sub_add_sub_cancel] using dvd_add d a
    · intro a
      convert dvd_sub a d using 1
      ring
  rw [e1]
  rcases step with ⟨h3,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨y,eq,hmod⟩ := geometric _ (lift u hu) (m^2)
    have hp : ¬ 3 ∣ m^2 := fun d => h3 (Nat.prime_three.dvd_of_dvd_pow d)
    have hy : ¬ (3:ℤ) ∣ y := by omega
    rw [eq,strip _ hy]
  have ha := lift u hu
  have hb : (3:ℤ) ∣ (u^2)^3-1 := by
    obtain ⟨y,e',_⟩ := geometric _ ha 3
    rw [e']
    exact dvd_mul_of_dvd_left ha _
  rw [show 2*(e+1) = 2*e+1+1 by omega, show (3:ℕ)^2=3*3 by decide,
    pow_mul, cube _ hb, cube _ ha]

theorem distinct : Good 7777 1 ∧ ¬Good 91528321 2 := by unfold Good; decide

#print axioms invariant
#print axioms distinct
end Numerator48
