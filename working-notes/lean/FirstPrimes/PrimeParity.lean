import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two independent parity witnesses for the middle third of the
half-interval at every prime above five. All sums are over ordinary
naturals. The parity tests only require a residue of 1 or 5 modulo 6.
The conversion to the Legendre symbol uses primality. -/

namespace FirstPrimes.PrimeParity
open Finset

def S (p v t : ℕ) := ∑ j ∈ Icc 1 t, j*v/p
def J (p v : ℕ) := ∑ j ∈ Icc (p/6+1) (p/2), j*v/p
def tri (t : ℕ) := ∑ j ∈ Icc 1 t, j

theorem split (p v : ℕ) : S p v (p/6) + J p v = S p v (p/2) := by
  unfold S J
  rw [← sum_union (by rw [disjoint_left]; simp only [mem_Icc]; omega)]
  congr 1
  ext j
  simp only [mem_Icc, mem_union]
  omega

private theorem tri_step (n : ℕ) : tri (n+1) = tri n + (n+1) := by
  have h : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext; simp only [mem_Icc,mem_insert]; omega
  unfold tri
  rw [h, sum_insert (by simp),add_comm]

private theorem tri_double (n : ℕ) : 2 * tri n = n*(n+1) := by
  induction n with
  | zero => simp [tri]
  | succ n ih => rw [tri_step, mul_add, ih]; ring

theorem tri_parity (n : ℕ) :
    tri n % 2 = 1 ↔ n % 4 = 1 ∨ n % 4 = 2 := by
  have e := congrArg (· % 4) (tri_double n)
  dsimp at e
  rw [Nat.mul_mod n (n+1),Nat.add_mod (n) 1] at e
  have t : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases t with t|t|t|t <;> rw [t] at e <;> omega

private theorem shifts {p : ℕ} (hp : 0 < p) (D t : ℕ) :
    S p (p+D) t = tri t + S p D t := by
  unfold S tri
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  rw [mul_add, mul_comm j p, Nat.mul_add_div hp]

/-- Count lattice points horizontally. A single formula handles
the two small offsets above a multiple and the offset minus one. -/
theorem heights {p z D x t K δ r : ℕ}
    (hp : 0 < p) (hz : 0 < z) (hx : 0 < x) (hd : δ ≤ 1)
    (sign : (δ = 0 ∧ 0 < r) ∨ (δ = 1 ∧ r = 0))
    (he : p + δ = z*D+r) (hr : r < x)
    (tk : t*x < p) (kt : p < (t+1)*x)
    (kl : K*x < D) (ku : D ≤ (K+1)*x) :
    S p D t + z * tri K = K*(t+δ) := by
  have hD : 0 < D := by omega
  have bound (j : ℕ) (hj : j ≤ t) : j*D/p ≤ K := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hp]
    have e := Nat.mul_le_mul_left j ku
    have f := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt (Nat.mul_le_mul_right x hj) tk)
      (Nat.succ_pos K)
    nlinarith
  have rows (j : ℕ) (hj : j ∈ Icc 1 t) :
      j*D/p = ∑ i ∈ Icc 1 K, if i ≤ j*D/p then 1 else (0 : ℕ) := by
    have b := bound j (mem_Icc.mp hj).2
    rw [sum_boole, show {i ∈ Icc 1 K | i ≤ j*D/p} = Icc 1 (j*D/p) by
      ext; simp only [mem_filter,mem_Icc]; omega, Nat.card_Icc]
    simp
  unfold S tri
  rw [sum_congr rfl rows, sum_comm, mul_sum, ← sum_add_distrib]
  have col (i : ℕ) (hi : i ∈ Icc 1 K) :
      (∑ j ∈ Icc 1 t, if i ≤ j*D/p then 1 else (0 : ℕ)) + z*i = t+δ := by
    obtain ⟨il,iu⟩ := mem_Icc.mp hi
    have iz : 0 < z*i := Nat.mul_pos hz il
    have ix : i*x < D := lt_of_le_of_lt (Nat.mul_le_mul_right x iu) kl
    have ir : i*r < D := lt_trans (Nat.mul_lt_mul_of_pos_left hr il) ix
    have id : i*δ < D := lt_of_le_of_lt (Nat.mul_le_mul_left i (show δ ≤ x by omega)) ix
    have zz : z*i < t+1 := by
      apply Nat.lt_of_mul_lt_mul_right (a := x)
      have e := Nat.mul_lt_mul_of_pos_left ix hz
      nlinarith
    have cond (j : ℕ) : i ≤ j*D/p ↔ z*i+1 ≤ j+δ := by
      rw [Nat.le_div_iff_mul_le hp]
      have ih := congrArg (i * ·) he
      dsimp at ih
      rcases sign with ⟨rfl,rp⟩|⟨rfl,rfl⟩
      · constructor
        · intro h
          by_contra! h'
          have a := Nat.mul_le_mul_right D (show j ≤ z*i by omega)
          have b := Nat.mul_pos il rp
          nlinarith
        · intro h
          have a := Nat.mul_le_mul_right D h
          nlinarith
      · constructor
        · intro h
          by_contra! h'
          have a := Nat.mul_le_mul_right D (show j+1 ≤ z*i by omega)
          nlinarith
        · intro h
          have a := Nat.mul_le_mul_right D (show z*i ≤ j by omega)
          nlinarith
    rw [sum_boole,show {j ∈ Icc 1 t | i ≤ j*D/p} = Icc (z*i+1-δ) t by
      ext; simp only [mem_filter,mem_Icc,cond]; omega, Nat.card_Icc]
    simp only [Nat.cast_id]
    omega
  rw [sum_congr rfl col, sum_const, Nat.card_Icc, smul_eq_mul]
  simp


theorem parity {p z D x t K δ r : ℕ}
    (hp : 0 < p) (hz : z % 2 = 1) (hx : 0 < x)
    (sign : (δ = 0 ∧ 0 < r) ∨ (δ = 1 ∧ r = 0))
    (he : p + δ = z*D+r) (hr : r < x)
    (tk : t*x < p) (kt : p < (t+1)*x)
    (kl : K*x < D) (ku : D ≤ (K+1)*x)
    (even : K = 0 ∨ (t+δ) % 2 = 0) :
    S p (p+D) t % 2 = (tri t + tri K) % 2 := by
  rw [shifts hp]
  have g := heights hp (by omega : 0 < z) hx (by omega : δ ≤ 1)
      sign he hr tk kt kl ku
  have right : K*(t+δ) % 2 = 0 := by
    rw [Nat.mul_mod]
    rcases even with e|e <;> simp [e]
  rw [← g, Nat.add_mod, Nat.mul_mod z, hz, one_mul] at right
  omega

private theorem powers24 (j : ℕ) :
    2^j % 24 = 1 ∨ 2^j % 24 = 2 ∨ 2^j % 24 = 4 ∨
    2^j % 24 = 8 ∨ 2^j % 24 = 16 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with e|e|e|e|e <;> rw [e] <;> decide

theorem parity24 (j h : ℕ) (hh : h % 2 = 1) :
    (2^(j+1) = 2 ∧ 2^(j+1)*h % 4 = 2) ∨
    (2^(j+1) = 4 ∧ 2^(j+1)*h % 8 = 4) ∨
    ((2^(j+1) % 24 = 8 ∨ 2^(j+1) % 24 = 16) ∧ 2^(j+1)*h % 8 = 0) := by
  match j with
  | 0 => left; norm_num; omega
  | 1 => right; left; norm_num; omega
  | i+2 =>
    right; right
    rw [show i+2+1 = i+3 by omega, pow_add, show (2:ℕ)^3=8 by decide]
    constructor
    · rw [Nat.mul_mod]
      rcases powers24 i with e|e|e|e|e <;> rw [e] <;> decide
    · rw [mul_right_comm, Nat.mul_mod_left]

theorem decomposition {n : ℕ} (hn : n ≠ 0) :
    ∃ j h : ℕ, h % 2 = 1 ∧ 6*n = 3*(2^(j+1)*h) := by
  obtain ⟨j,h,hh,e⟩ := Nat.exists_eq_two_pow_mul_odd hn
  exact ⟨j,h,Nat.odd_iff.mp hh,by rw [e,pow_succ]; ring⟩

set_option maxHeartbeats 1200000 in
theorem signparity {p D h δ r : ℕ}
    (_hp : p % 6 = 1 ∨ p % 6 = 5) (hh : h % 2 = 1)
    (_hd : D ≠ 0)
    (sig : (δ = 0 ∧ r = 1) ∨ (δ = 1 ∧ r = 0))
    (e : p+δ = 3*(D*h)+r)
    (cases : (D = 2 ∧ D*h % 4 = 2) ∨ (D = 4 ∧ D*h % 8 = 4) ∨
      ((D % 24 = 8 ∨ D % 24 = 16) ∧ D*h % 8 = 0)) :
    J p (p+D) % 2 = 1 := by
  have he : p+δ = 3*h*D+r := by rw [e];ring
  have sg : δ = 0 ∧ 0 < r ∨ δ = 1 ∧ r = 0 := by omega
  have h2 := parity (x:=2) (t:=p/2) (K:=(D-1)/2)
    (by omega : 0 < p) (by omega : 3*h % 2 = 1) (by decide) sg he
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h6 := parity (x:=6) (t:=p/6) (K:=(D-1)/6)
    (by omega : 0 < p) (by omega : 3*h % 2 = 1) (by decide) sg he
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have a := split p (p+D)
  have b := tri_parity (p/2)
  have c := tri_parity (p/6)
  have d := tri_parity ((D-1)/2)
  have f := tri_parity ((D-1)/6)
  have length : p/2 = p/6 + D*h := by omega
  have x : tri (p/2) % 2 = (tri (p/6) + D*h/2) % 2 := by
    have ev : D*h % 2 = 0 := by omega
    clear h2 h6 d f sig cases e he _hp sg a hh _hd
    omega
  have y : (tri ((D-1)/2) + tri ((D-1)/6) + D*h/2) % 2 = 1 := by
    clear x h2 h6 b c a sig e he _hp sg hh length
    rcases cases with ⟨e1,e2⟩|⟨e1,e2⟩|⟨e1,e2⟩ <;> omega
  clear b c d f cases he sig sg
  omega
private theorem short_odd (p : ℕ) (hp : 5 < p) (ht : p/6 % 2 = 1) :
    S p (2*p-1) (p/6) % 2 = 1 := by
  have h (j : ℕ) (hj : j ∈ Icc 1 (p/6)) : j*(2*p-1)/p+1 = 2*j := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    have low : 2*j-1 ≤ j*(2*p-1)/p := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
      have a := Nat.sub_add_cancel (by omega : 1 ≤ 2*j)
      have b := Nat.sub_add_cancel (by omega : 1 ≤ 2*p)
      nlinarith [congrArg (· * p) a,congrArg (j * ·) b,show j ≤ p by omega]
    have high : j*(2*p-1)/p < 2*j := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
      have b := Nat.sub_add_cancel (by omega : 1 ≤ 2*p)
      nlinarith [congrArg (j * ·) b]
    omega
  have e := sum_congr (s₁:=Icc 1 (p/6)) rfl h
  rw [sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul, ← mul_sum] at e
  unfold S
  omega

theorem nonzero (p : ℕ) (hp : p % 6 = 1 ∨ p % 6 = 5) (big : 5 < p) :
    ∃ v, v%2 = 1 ∧ p.Coprime v ∧ J p v % 2 = 1 := by
  obtain ⟨j,h,hh,e⟩ := decomposition (by omega : (p+1)/6 ≠ 0)
  have co : p.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  refine ⟨p + 2^(j+1),by rw [pow_succ];omega,
    Nat.coprime_self_add_right.mpr (co.pow_right _),?_⟩
  rcases hp with h1|h1
  · exact signparity (δ:=0) (r:=1) (.inl h1) hh (pow_ne_zero _ (by decide))
      (.inl ⟨rfl,rfl⟩) (by omega) (parity24 j h hh)
  · exact signparity (δ:=1) (r:=0) (.inr h1) hh (pow_ne_zero _ (by decide))
      (.inr ⟨rfl,rfl⟩) (by omega) (parity24 j h hh)

theorem nonzero_short (p : ℕ) (hp : p % 6 = 1 ∨ p % 6 = 5) (big : 5 < p) :
    ∃ v, v%2 = 1 ∧ p.Coprime v ∧ S p v (p/6) % 2 = 1 := by
  by_cases ht : p/6 % 2 = 1
  · refine ⟨2*p-1,by omega,?_,short_odd p big ht⟩
    rw [show 2*p-1 = p+(p-1) by omega,Nat.coprime_self_add_right,
      Nat.coprime_self_sub_right (by omega)]
    simp
  obtain ⟨j,h,hh,e⟩ := decomposition (by omega : p/6 ≠ 0)
  have co : p.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  refine ⟨p + 2^(j+1),by rw [pow_succ];omega,
    Nat.coprime_self_add_right.mpr (co.pow_right _),?_⟩
  have D := parity24 j h hh
  have hd : 0 < 2^(j+1) := by positivity
  have he : p + 0 = 3*h*2^(j+1)+p%6 := by
    rw [show 3*h*2^(j+1)=3*(2^(j+1)*h) by ring, ← e]; omega
  have g := parity (x:=6) (K:=(2^(j+1)-1)/6) (t:=p/6)
    (by omega : 0 < p) (by omega : 3*h % 2 = 1) (by decide) (.inl ⟨rfl,by omega⟩) he
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [g]
  have a := tri_parity (p/6)
  have b := tri_parity ((2^(j+1)-1)/6)
  have _lower : 0 ≤ 2^(j+1)/24 := Nat.zero_le _
  clear co he hh hp big g
  rcases D with ⟨e1,e2⟩|⟨e1,e2⟩|⟨e1,e2⟩ <;> omega

private theorem residue (p : ℕ) (hp : p.Prime) (big : 5 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have ho := (hp.mod_two_eq_one_iff_ne_two).mpr (by omega)
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with e|e <;> omega
  omega

theorem witnesses (p : ℕ) [hp : Fact p.Prime] (big : 5 < p) :
    (∃ v : ℕ, v%2 = 1 ∧ p.Coprime v ∧ J p v % 2 = 1) ∧
    (∃ v : ℕ, v%2 = 1 ∧ p.Coprime v ∧ (-1:ℤ)^(J p v) ≠ legendreSym p v) := by
  have r := residue p hp.out big
  refine ⟨nonzero p r big,?_⟩
  obtain ⟨v,hv,co,sv⟩ := nonzero_short p r big
  refine ⟨v,hv,co,?_⟩
  have nz : (v : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hp.out.coprime_iff_not_dvd.mp co
  have ei := ZMod.eisenstein_lemma (p:=p) (by omega) hv nz
  rw [show Ico 1 (p / 2).succ = Icc 1 (p/2) by
    ext; simp only [mem_Icc,mem_Ico]; omega] at ei
  change legendreSym p v = (-1:ℤ)^S p v (p/2) at ei
  rw [ei,← split p v,pow_add,neg_one_pow_eq_pow_mod_two (S p v (p/6)),sv]
  norm_num
  have nn : (-1:ℤ) ^ J p v ≠ 0 := pow_ne_zero _ (by decide)
  omega

end FirstPrimes.PrimeParity
