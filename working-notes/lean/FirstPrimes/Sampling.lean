import FirstPrimes.SmallFactors
import FirstPrimes.AllSigns

/-! Decimate first, before applying the sign lemma. This avoids the general
interval reduction for repeated primes other than three. -/
namespace FirstPrimes.Sampling
open FirstPrimes.Lucas FirstPrimes.LucasTarget FirstPrimes.AllSigns

variable {P C : ℤ} {m k p : ℕ}

theorem oddV (a : Admissible P C) (h : ¬3 ∣ m) : Odd (V P C m) := by
  induction m using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨x,hx⟩ := a.oddP
    obtain ⟨y,hy⟩ := a.oddC
    match n with
    | 0 => exact False.elim (h (dvd_zero _))
    | 1 => exact a.oddP
    | 2 =>
      refine ⟨2*x^2+2*x+C,?_⟩
      simp [V,hx];ring
    | n+3 =>
      obtain ⟨z,hz⟩ := ih n (by omega) (by omega)
      refine ⟨(2*x^2+2*x+y+1)*V P C (n+1)+(2*x*y+x+y)*V P C n+z,?_⟩
      rw [V.eq_3,V.eq_3]
      change P*(P*V P C (n+1)+C*V P C n)+C*V P C (n+1) = _
      linear_combination hz + (P*V P C (n+1)+(2*x+1)*V P C (n+1)+C*V P C n)*hx +
        (V P C (n+1)+(2*x+1)*V P C n)*hy

theorem valid (a : Admissible P C) (h : ¬3 ∣ m) :
    Admissible (V P C m) (-(-C)^m) := by
  have r := regular_sample (P:=P) (C:=C)
    ⟨a.pos, by have hC := Int.odd_iff.mp a.oddC;omega,a.cop,a.disc⟩ (show 0<m by omega)
  exact ⟨r.pos,r.cop,oddV a h,a.oddC.neg.pow.neg,r.disc⟩

def Good (n : ℕ) := ∀ P C : ℤ, Admissible P C → ∃ p, OddAt P C p n

theorem sample (hm : ¬3 ∣ m) (hk : 0<k) (hs : Supported m k) (g : Good k) :
    Good (m*k) := by
  intro P C a
  obtain ⟨p,h⟩ := g _ _ (valid a hm)
  exact ⟨p,odd_transfer (by omega) hk hs h⟩

theorem small (m a b : ℕ) (h : b≤a) (hb : 0<b) (hm : 0<m)
    (g : Good (2^b*m)) : Good (2^a*m) := by
  rw [← Nat.sub_add_cancel h,pow_add,mul_assoc]
  apply sample (fun d => (by decide : ¬(3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow d))
    (by positivity) _ g
  intro p pr d
  have eq := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d)
  subst p
  exact dvd_mul_of_dvd_left (dvd_pow_self _ hb.ne') _

theorem strip (base : ∀ m : ℕ, 5<m → Odd m → Reduced m ∨ m=25 → ∀ a, Good (2^a*m))
    (m : ℕ) (big : 5<m) (o : Odd m) (a : ℕ) : Good (2^a*m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases red : Reduced m
    · exact base _ big o (.inl red) _
    unfold Reduced at red
    push_neg at red
    obtain ⟨p,pr,ne,⟨k,eq⟩⟩ := red
    rw [mul_assoc] at eq
    have dp : p ∣ m := ⟨_,eq⟩
    have l := lower o pr dp
    have op := pr.eq_two_or_odd.resolve_left (by omega)
    have bound : 5≤p := by omega
    have pk : 0<p*k := Nat.pos_of_dvd_of_pos ⟨p,eq.trans (mul_comm _ _)⟩ (by omega : 0<m)
    by_cases sm : p*k≤5
    · have kp : 0<k := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) pk
      have b := Nat.le_mul_of_pos_right p kp
      exact base _ big o (.inr (by rw [eq,show p*k=5 by omega,show p=5 by omega];rfl)) _
    have g := ih (p*k) (by rw [eq];exact lt_mul_of_one_lt_left pk pr.one_lt)
      (by omega) (Nat.odd_mul.mp (eq ▸ o : Odd (p*(p*k)))).2
    rw [eq,mul_left_comm]
    apply sample (fun h => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp h).symm)
      (by positivity) _ g
    intro r hr dr
    rw [(Nat.prime_dvd_prime_iff_eq hr pr).mp dr]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem powers (a : ℕ) (h : 13≤2^a) : Good (2^a) := by
  have l : 4≤a := by
    by_contra! b
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : a≤3)
    omega
  simpa using small 1 a 4 l (by decide) (by decide) (fun _ _ t => SmallFactors.at16 t)

theorem triple (a : ℕ) (h : 13≤2^a*3) : Good (2^a*3) := by
  have l : 3≤a := by
    by_contra! b
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : a≤2)
    omega
  exact small 3 a 3 l (by decide) (by decide) (fun _ _ t => SmallFactors.at24 t)

end FirstPrimes.Sampling
