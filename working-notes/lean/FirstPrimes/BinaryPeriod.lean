import FirstPrimes.PeriodDifference

namespace FirstPrimes.BinaryPeriod
open FirstPrimes.DoubleCorr FirstPrimes.PeriodBridge FirstPrimes.PeriodDifference
open FirstPrimes.TransferBits FirstPrimes.MobiusParity FirstPrimes.TripleLift
open FirstPrimes.BuildPath FirstPrimes.ResidueMoves FirstPrimes.FloorBoundary
open FirstPrimes.UnitOrbit FirstPrimes.ExceptionalOrbit

abbrev F := ZMod 2

variable {n k : ℕ} [NeZero n] {ps : List ℕ}

def cube : List ℕ → (ZMod n → F) → ZMod n → F
  | [], f, x => f x
  | p::xs, f, x => cube xs f x + cube xs f (p*x)

def corr (n : ℕ) [NeZero n] (x : ZMod n) : F := B n x

theorem castE (l : Level k ps) (u : ℕ) :
    (E k ps n (k*u):F) = cube ps (corr n) (2*u) := by
  let g (z : ℤ) := leaf n (k*u) (k/z.natAbs)
  have h : OnCube (fun z => (g z:F) = corr n (z.natAbs*(2*u))) (primes ps) 1 := by
    apply support l.pos (by simpa using l.dvd') (by decide) l.pos'
    intro z v hv eq
    have ez := congrArg Int.natAbs eq
    simp only [Int.natAbs_natCast,Int.natAbs_mul] at ez
    have hz : 0 < z.natAbs := Nat.pos_of_ne_zero (by
      intro he;rw [he,zero_mul] at ez;exact l.pos.ne' ez)
    obtain ⟨b,hb⟩ := Odd.of_dvd_nat l.odd (show v ∣ k by rw [ez];exact dvd_mul_left _ _)
    have bit : (v:F) = 1 := by rw [hb];push_cast;rw [show (2:F)=0 by decide];ring
    unfold g leaf corr
    rw [ez,Nat.mul_div_cancel_left _ hz,mul_comm z.natAbs v,mul_assoc,Nat.mul_div_cancel_left _ hv]
    push_cast
    rw [bit,one_mul,mul_left_comm]
  have aux (xs : List ℕ) (z : ℤ)
      (e : OnCube (fun y => (g y:F) = corr n (y.natAbs*(2*u))) (primes xs) z) :
      (alt (primes xs) g z:F) = cube xs (corr n) (z.natAbs*(2*u)) := by
    induction xs generalizing z with
    | nil => exact e
    | cons p xs ih =>
      obtain ⟨e0,e1⟩ := e
      rw [show primes (p::xs) = (p:ℤ)::primes xs by rfl,alt,Int.cast_sub,CharTwo.sub_eq_add,
        ih _ e0,ih _ e1,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,mul_assoc,cube]
  simpa [E,g] using aux ps 1 h

omit [NeZero n] in
theorem parity {P Q : ℚ} {e : ℤ}
    (a : ∃ z : ℤ, P = 16*(z:ℚ)) (b : ∃ z : ℤ, Q = 16*(z:ℚ))
    (d : ∃ z : ℤ, (n:ℚ)^2*(P-Q) = 64*(z:ℚ)-24*e) : (e:F) = 0 := by
  obtain ⟨x,rfl⟩ := a
  obtain ⟨y,rfl⟩ := b
  obtain ⟨z,h⟩ := d
  have r : 16*((n:ℤ)^2*(x-y)) = 64*z-24*e := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    linear_combination h
  obtain ⟨w,hw⟩ : (2:ℤ) ∣ e := by omega
  rw [hw,Int.cast_mul,Int.cast_ofNat,show (2:F)=0 by decide,zero_mul]

theorem represent [Nontrivial (ZMod n)] (o : Odd n) (x : ZMod n) (h : IsUnit x) :
    ∃ u : ℕ, 0 < u ∧ u.Coprime n ∧ x = 2*u := by
  let y := (↑((two o).unit⁻¹):ZMod n)*x
  have hy : IsUnit y := (Units.isUnit _).mul h
  refine ⟨y.val,Nat.pos_of_ne_zero (fun e => hy.ne_zero (by rw [← ZMod.natCast_zmod_val y,e,Nat.cast_zero])),?_,?_⟩
  · rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val];exact hy
  · rw [ZMod.natCast_zmod_val]
    exact (Units.mul_inv_cancel_left (two o).unit x).symm

variable [Nontrivial (ZMod n)]

theorem adjoined {d q : ℕ} [Fact q.Prime] (l : Level k ps)
    (up : Level (3*k) (3::ps)) (no : ¬ 3 ∣ k) (full : Full k ps) (cover : Covers (3*k) (3::ps))
    (eq : k = d*q) (co : d.Coprime q) (big : 1 < d) (hq : 7 ≤ q)
    (sign : Invariant k ∨ Twist k d q)
    (o : Odd n) (hn : (3*k).Coprime n) (x : ZMod n) (hx : IsUnit x) :
    cube (3::ps) (corr n) x = 0 := by
  obtain ⟨u,hu,h,rfl⟩ := represent o x hx
  have hc := mul_pos up.pos hu
  have cp := hn.mul_left h
  have e (c : ℕ) (p : 0 < c) (r : c.Coprime n) (dv : 3*k ∣ c) :
      ∃ z : ℤ, period (3*k) (3::ps) (n,c) = 16*(z:ℚ) := by
    apply SignPeriod.adjoined l up no full cover eq co big hq sign
    · dsimp only;exact_mod_cast p
    · dsimp only;exact_mod_cast o
    · simpa using r.symm
    · dsimp only;exact_mod_cast dv
  rw [← castE up]
  have dv := dvd_mul_right (3*k) u
  exact parity (e _ hc cp dv)
    (e _ (by positivity) ((copTwo o).mul_left cp) (dvd_mul_of_dvd_right dv 2))
    (difference up o hc cp dv)

theorem paired (l : Level k ps) (up : Level (3*k) ps) (div : 3 ∣ k)
    (cover : Covers (3*k) ps) (full : Full (3*k) ps) (sign : Invariant (3*k))
    (o : Odd n) (hn : (3*k).Coprime n) (x : ZMod n) (hx : IsUnit x) :
    cube (3::ps) (corr n) x = 0 := by
  obtain ⟨u,hu,h,rfl⟩ := represent o x hx
  have hc := mul_pos up.pos hu
  have cp := hn.mul_left h
  have e (c : ℕ) (p : 0 < c) (r : c.Coprime n) (dv : 3*k ∣ c) :
      ∃ z : ℤ, period (3*k) ps (n,c) - period k ps (n,c) = 16*(z:ℚ) := by
    apply SignPeriod.paired l up div cover full sign
    · dsimp only;exact_mod_cast p
    · dsimp only;exact_mod_cast o
    · simpa using r.symm
    · dsimp only;exact_mod_cast dv
  have dv := dvd_mul_right (3*k) u
  obtain ⟨a,ha⟩ := difference up o hc cp dv
  obtain ⟨b,hb⟩ := difference l o hc cp (dvd_trans (dvd_mul_left k 3) dv)
  rw [cube,Nat.cast_ofNat,show (3:ZMod n)*(2*u)=2*↑(3*u:ℕ) by push_cast;ring,← castE up,← castE l,
    show k*(3*u) = 3*k*u by ring,← CharTwo.sub_eq_add,← Int.cast_sub]
  refine parity (n:=n) (e _ hc cp dv)
    (e _ (by positivity) ((copTwo o).mul_left cp) (dvd_mul_of_dvd_right dv 2)) ⟨a-b,?_⟩
  rw [Int.cast_sub,Int.cast_sub]
  linear_combination ha - hb

end FirstPrimes.BinaryPeriod
