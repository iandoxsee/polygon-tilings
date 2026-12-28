import FirstPrimes.QuadraticMoment
namespace FirstPrimes.SquareCorrection
open FirstPrimes.MobiusParity FirstPrimes.TransferBits FirstPrimes.TripleLift

def factor (n p v : ℕ) := if p*v.gcd n ∣ n then p else 1

theorem split_gcd (n p v : ℕ) (hp : p.Prime) (hv : 0 < v) :
    (p*v).gcd n = factor n p v * v.gcd n := by
  let g := v.gcd n
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ hv
  have gv : g ∣ v := Nat.gcd_dvd_left _ _
  have gn : g ∣ n := Nat.gcd_dvd_right _ _
  have e : (p*v).gcd n = g * (p.gcd (n/g)) := by
    have co := Nat.coprime_div_gcd_div_gcd gp
    change (v/g).Coprime (n/g) at co
    rw [← co.gcd_mul_left_cancel p,← Nat.gcd_mul_left,← mul_assoc,
      Nat.mul_div_cancel' gv,Nat.mul_div_cancel' gn,mul_comm v]
  rw [e,mul_comm g]
  unfold factor
  change p.gcd (n/g) * g = (if p*g ∣ n then p else 1)*g
  rw [mul_comm p g]
  simp only [← Nat.dvd_div_iff_mul_dvd gn]
  split
  next h => rw [Nat.gcd_eq_left h]
  next h => rw [(hp.coprime_iff_not_dvd.mpr h).gcd_eq_one]

theorem independent (n p q v : ℕ) (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (hv : 0 < v) : factor n p (q*v) = factor n p v := by
  have co : p.Coprime (factor n q v) := by
    unfold factor
    split
    · exact hp.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq hp hq).mp ne)
    · exact Nat.coprime_one_right _
  have iff : p*(q*v).gcd n ∣ n ↔ p*v.gcd n ∣ n := by
    rw [mul_comm p,← Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_right _ _),
      mul_comm p,← Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_right _ _)]
    have h : n/v.gcd n = factor n q v * (n/(q*v).gcd n) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left _ hv)
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),← mul_assoc,mul_comm (v.gcd n),
        ← split_gcd n q v hq hv,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    rw [h]
    exact ⟨(dvd_mul_of_dvd_right · _), co.dvd_of_dvd_mul_left⟩
  simp only [factor,iff]

def G (v n : ℕ) := ((v.gcd n : ℤ)^2)

theorem mixed (n p q v : ℕ) (hp : p.Prime) (hq : q.Prime)
    (po : Odd p) (qo : Odd q) (ne : p ≠ q) (hv : 0 < v) :
    64 ∣ G (p*(q*v)) n - G (p*v) n - (G (q*v) n - G v n) := by
  have div (r : ℕ) (ho : Odd r) : (8 : ℤ) ∣ (factor n r v : ℤ)^2 - 1 := by
    have hh : Odd (factor n r v) := by unfold factor;split;exact ho;decide
    obtain ⟨m,hm⟩ : Odd (factor n r v : ℤ) := by exact_mod_cast hh
    rw [hm]
    rcases Int.even_or_odd m with ⟨s,hs⟩|⟨s,hs⟩
    · exact ⟨2*s^2+s, by rw [hs];ring⟩
    · exact ⟨2*s^2+3*s+1, by rw [hs];ring⟩
  obtain ⟨r,hr⟩ := div p po
  obtain ⟨s,hs⟩ := div q qo
  refine ⟨r*s*G v n,?_⟩
  unfold G
  rw [split_gcd n p _ hp (mul_pos hq.pos hv), independent _ _ _ _ hp hq ne hv,
    split_gcd n q _ hq hv,split_gcd n p _ hp hv]
  push_cast
  linear_combination ((factor n q v:ℤ)^2-1)*(v.gcd n:ℤ)^2*hr + 8*r*(v.gcd n:ℤ)^2*hs

def entry (k n : ℕ) (x : ℤ) := G (k/x.natAbs) n

theorem entry_eq {k : ℕ} (n v : ℕ) (hk : 0 < k) (x : ℤ)
    (eq : (k : ℤ) = x*v) : entry k n x = G v n := by
  have e := congrArg Int.natAbs eq
  simp only [Int.natAbs_natCast,Int.natAbs_mul] at e
  have hx : 0 < x.natAbs := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at e;omega)
  unfold entry
  rw [e,Nat.mul_div_cancel_left v hx]

theorem correction {k : ℕ} {ps : List ℕ} (l : Level k ps) (n : ℕ) :
    64 ∣ alt (primes ps) (entry k n) 1 := by
  have aux (qs : List ℕ) (h : ∀ p ∈ qs, p.Prime ∧ Odd p)
      (nd : qs.Nodup) (len : 2 ≤ qs.length) (x : ℤ) (hx : 0 < x)
      (dvd : x * qs.prod ∣ (k:ℤ)) : 64 ∣ alt (primes qs) (entry k n) x := by
    induction qs generalizing x with
    | nil => simp at len
    | cons p qs ih =>
      obtain ⟨hp,op⟩ := h p (by simp)
      obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nd
      have ht : ∀ q ∈ qs, Nat.Prime q ∧ Odd q := fun q hq => h q (by simp [hq])
      rw [List.prod_cons,Nat.cast_mul] at dvd
      match qs with
      | [] => simp at len
      | [q] =>
        obtain ⟨hq,oq⟩ := ht q (by simp)
        simp only [List.prod_cons,List.prod_nil,mul_one] at dvd
        obtain ⟨z,hz⟩ := dvd
        have zp : 0 < z := pos_of_mul_pos_right (by rw [← hz];exact_mod_cast l.pos)
          (by positivity)
        let v := z.toNat
        have ev : (v:ℤ) = z := Int.toNat_of_nonneg zp.le
        have hne : p ≠ q := by simpa using ne
        have e : (k:ℤ) = x*↑(p*(q*v)) := by push_cast;rw [ev,hz];ring
        simp only [primes,List.map_cons,List.map_nil,alt]
        rw [entry_eq n _ l.pos x e,entry_eq n (p*v) l.pos (q*x) (by rw [e];push_cast;ring),
          entry_eq n (q*v) l.pos (p*x) (by rw [e];push_cast;ring),
          entry_eq n v l.pos (q*(p*x)) (by rw [e];push_cast;ring)]
        exact mixed n p q v hp hq op oq hne (by omega)
      | q::r::rs =>
        rw [primes,List.map_cons,alt]
        apply dvd_sub
        · apply ih ht nd' (by simp) x hx
          rw [mul_left_comm] at dvd
          exact dvd_trans (dvd_mul_left _ _) dvd
        · apply ih ht nd' (by simp) (p*x) (mul_pos (by exact_mod_cast hp.pos) hx)
          rwa [mul_assoc,mul_left_comm]
  exact aux ps l.hp l.nd l.len 1 (by decide) (by rw [one_mul];exact_mod_cast l.dvd)
end FirstPrimes.SquareCorrection
