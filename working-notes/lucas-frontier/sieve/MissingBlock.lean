import ReturnBlocks

/-! The case q+1 = 2Dh. Blocks here start at offset zero.
In the last half-block the level test selects offsets 1 modulo 3.
The other test selects either 0 or 2. Units omitted one residue,
so these two selected classes cannot both have odd count if the
total count is odd. -/

namespace FirstPrimes.ReturnBlocks.Missing
open Finset
variable {h s m q r i j v t : ℕ}

private theorem twice (x : Bit) : x+x = 0 := by revert x; decide

def span (f : ℕ → Bit) (z t : ℕ) := ∑ v ∈ range t, f (z+v)

theorem split_span (f : ℕ → Bit) (z t u : ℕ) :
    span f z (t+u) = span f z t + span f (z+t) u := by
  simp only [span, sum_range_add, Nat.add_assoc]

theorem full (h2 : 2 < h) (hm : h ∣ m) (z : ℕ) :
    span (unitAt h) z m = 0 := by
  cases z with
  | succ z =>
    simpa [segment, span, Nat.add_assoc, Nat.add_comm 1] using half_count h2 hm z
  | zero =>
    have e := half_count h2 hm 0
    have w := unit_shift hm 0
    rw [zero_add] at w
    have d := split_span (unitAt h) 0 1 m
    rw [Nat.add_comm 1 m, split_span] at d
    have k : span (unitAt h) (0+1) m = 0 := by
      simpa [span, segment, Nat.add_comm 1] using e
    rw [k] at d
    simp [span, w] at d
    simpa [span] using d

def pick (h z c v : ℕ) : Bit := if v%3=c then unitAt h (z+v) else 0

def part (h z c t : ℕ) : Bit := ∑ v ∈ range t, pick h z c v

theorem unit_three (s j : ℕ) :
    unitAt (3*s) j = if j%3=0 then 0 else unitAt s j := by
  simp only [unitAt, Nat.coprime_mul_iff_left,
    (show Nat.Prime 3 by decide).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> simp_all

theorem pick_reduced (s z c v : ℕ) :
    pick (3*s) z c v =
    if v%3=c then (if (z+c)%3=0 then 0 else unitAt s (z+v)) else 0 := by
  rw [pick, unit_three]
  split
  next hv =>
    rw [show (z+v)%3=(z+c)%3 by omega]
  · rfl

theorem one_period (hs : 2<s) (hs3 : ¬ 3 ∣ s) (z c : ℕ) (hc : c<3) :
    part (3*s) z c (3*s) = 0 := by
  have eq : part (3*s) z c (3*s) =
      ∑ v ∈ range s, (if (z+c)%3=0 then 0 else unitAt s (z+v)) := by
    unfold part
    rw [show 3*s=s+(s+s) by omega, sum_range_add, sum_range_add, ← sum_add_distrib,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    rw [show s+(s+s)=3*s by omega]
    simp only [pick_reduced, show z+(s+v)=z+v+s by omega,
      show z+(s+(s+v))=z+v+s+s by omega, unit_shift (dvd_refl s)]
    rw [Nat.dvd_iff_mod_eq_zero] at hs3
    split_ifs <;> simp
    all_goals rcases (show s%3=1 ∨ s%3=2 by omega) with e|e <;>
      rcases (show v%3=0 ∨ v%3=1 ∨ v%3=2 by omega) with a|a|a <;> omega
  rw [eq]
  by_cases u : (z+c)%3=0
  · simp [u]
  · simp only [if_neg u]
    exact full hs (dvd_refl s) z

theorem part_add (hh : 3 ∣ h) (hm : h ∣ m) (z c t : ℕ) :
    part h z c (m+t) = part h z c m + part h z c t := by
  unfold part
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro v _
  have d := Nat.dvd_iff_mod_eq_zero.mp (hh.trans hm)
  rw [pick, pick, show (m+v)%3=v%3 by omega, show z+(m+v)=z+v+m by omega, unit_shift hm]

theorem part_full (hs : 2<s) (hs3 : ¬ 3 ∣ s) (he : h=3*s)
    (hm : h ∣ m) (z c : ℕ) (hc : c<3) : part h z c m = 0 := by
  subst h
  obtain ⟨d,rfl⟩ := hm
  induction d with
  | zero => simp [part]
  | succ d ih =>
    rw [Nat.mul_succ, Nat.add_comm, part_add (dvd_mul_right 3 s) (dvd_refl _),
      one_period hs hs3 z c hc, ih, zero_add]

theorem part_all (h z t : ℕ) :
    span (unitAt h) z t = part h z 0 t + part h z 1 t + part h z 2 t := by
  unfold span part
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  unfold pick
  split_ifs <;> simp
  all_goals omega

theorem omitted (hh : 3 ∣ h) (z t : ℕ) :
    part h z 0 t = 0 ∨ part h z 1 t = 0 ∨ part h z 2 t = 0 := by
  have f (c : ℕ) (e : (z+c)%3=0) : part h z c t = 0 := by
    apply sum_eq_zero
    intro v _
    rw [pick]
    split
    next w =>
      have d : 3 ∣ z+v := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      simp [unitAt, Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) hh d]
    · rfl
  rcases (show (z+0)%3=0 ∨ (z+1)%3=0 ∨ (z+2)%3=0 by omega) with a|a|a
  · exact .inl (f 0 a)
  · exact .inr (.inl (f 1 a))
  · exact .inr (.inr (f 2 a))

theorem odd_part (hh : 3 ∣ h) {z t : ℕ} (mass : span (unitAt h) z t = 1)
    (lev : part h z 1 t = 1) : part h z 0 t = 0 ∧ part h z 2 t = 0 := by
  rw [part_all, lev] at mass
  rcases omitted hh z t with a|a|a
  · rw [a, zero_add] at mass
    exact ⟨a, add_left_cancel (mass.trans (add_zero _).symm)⟩
  · exact False.elim (zero_ne_one (a.symm.trans lev))
  · rw [a, add_zero] at mass
    exact ⟨add_right_cancel (mass.trans (zero_add _).symm), a⟩

def levelNeg (h q j : ℕ) : Bit :=
  unitAt h j * ((S (3*q) j (2*q+1) + S 3 j (2*q+1) : ℕ) : Bit)

def both (h q j : ℕ) : Bit :=
  unitAt h j * ((S q j (q+2) + S q j ((5*q+2)/3) : ℕ) : Bit)

private theorem div_exact {x a : ℕ} (hv : v < q) (he : x = a*q+v) :
    x/q = a := by
  rw [he, Nat.add_comm, Nat.mul_comm a q, Nat.add_mul_div_left _ _ (by omega : 0<q),
    Nat.div_eq_of_lt hv, zero_add]

private theorem cast_test {a : ℕ} {p : Prop} [Decidable p] (x : Bit)
    (e : a%2 = if p then 1 else 0) : x * (a : Bit) = if p then x else 0 := by
  have w : (a : Bit) = ((a%2 : ℕ) : Bit) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact (Nat.mod_mod _ _).symm
  rw [w,e]
  split <;> simp

theorem level_eq (hh : 3 ∣ h) (hq : q%3=2) (hv : v<q) (i : ℕ) :
    levelNeg h q (i*q+v) = pick h (i*q) 1 v := by
  generalize hj : i*q+v = j
  unfold pick
  rw [hj]
  by_cases hj3 : 3 ∣ j
  · simp [levelNeg, unitAt, Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) hh hj3]
  have d : (2*q+1)*j/q = 2*j+i := by
    apply div_exact hv
    rw [← hj]; ring
  have u : S 3 j (2*q+1) % 2 = 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hj3
    rw [S, show 2*q+1=6*(q/3)+5 by omega, add_mul, mul_assoc 6]
    rcases (show j%3=1 ∨ j%3=2 by omega) with e|e <;> omega
  unfold levelNeg
  apply cast_test
  change ((2*q+1)*j/(3*q) + j/(3*q) + S 3 j (2*q+1))%2 = _
  rw [Nat.mul_comm 3 q, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, d,
    div_exact hv hj.symm]
  have b : j%3 = (2*i+v)%3 := by
    rw [← hj, Nat.add_mod, Nat.mul_mod, hq, Nat.mul_comm (i%3), Nat.add_mod (2*i), Nat.mul_mod 2 i 3]
  rw [Nat.dvd_iff_mod_eq_zero] at hj3
  rcases (show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega) with a|a|a <;>
    rcases (show j%3=1 ∨ j%3=2 by omega) with l|l <;> split <;> omega

private theorem both_floor (hr : 3*r=5*q+2) (hj : 2*j=i*q+v) (hv : v<q) :
    r*j/q = (5*j+i)/3 := by
  have he : 3*(r*j) = (5*j+i)*q + v := by
    rw [← mul_assoc, hr]
    nlinarith only [hj]
  have d := div_exact hv he
  rw [← d, Nat.div_div_eq_div_mul, mul_comm q 3, Nat.mul_div_mul_left _ _ (by decide : 0 < 3)]

private theorem both_arith (i j w b v : ℕ) (hj : j%3=(2*i+v)%3) (hb : b≤1) :
    (j+(2*i+b)+w+((5*j+(2*i+b))/3+w))%2 =
    if v%3=(if b=0 then 2 else 0) then 1 else 0 := by
  rcases (show b=0 ∨ b=1 by omega) with a|a <;>
    rcases (show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega) with d|d|d <;>
    rcases (show v%3=0 ∨ v%3=1 ∨ v%3=2 by omega) with l|l|l <;>
    simp [a, l] <;> omega

theorem both_eq (hq : q%3=2) (he : q+1=2*m) (hv : v<q) (i : ℕ) :
    both h q (i*q+v) = pick h (i*q) (if v<m then 2 else 0) v := by
  generalize hj : i*q+v = j
  unfold pick
  rw [hj]
  have b : j%3 = (2*i+v)%3 := by
    rw [← hj, Nat.add_mod, Nat.mul_mod, hq, Nat.mul_comm (i%3), Nat.add_mod (2*i), Nat.mul_mod 2 i 3]
  let d := if v<m then 0 else 1
  have hd : d≤1 := by unfold d; split <;> omega
  have hh : 2*j=(2*i+d)*q+(2*v-d*q) := by
    rw [← hj, mul_add, add_mul (2*i) d q, ← mul_assoc]
    unfold d
    split <;> simp; omega
  have hrem : 2*v-d*q<q := by unfold d; split <;> simp <;> omega
  unfold both
  apply cast_test
  have aux : (q+2)*j/q = j+(2*i+d) := by
    apply div_exact hrem
    rw [add_mul q, mul_comm q, hh, add_mul j, add_assoc]
  unfold S
  rw [aux, both_floor (by omega : 3*((5*q+2)/3)=5*q+2) hh hrem,
    both_arith _ _ _ _ _ b hd]
  unfold d
  split <;> simp

theorem half_bits (hh : 3 ∣ h) (hq : q%3=2) (i t : ℕ) (ht : t≤q) :
    span (levelNeg h q) (i*q) t = part h (i*q) 1 t := by
  apply sum_congr rfl
  intro v hv
  exact level_eq hh hq (lt_of_lt_of_le (mem_range.mp hv) ht) i

theorem first_bits (hq : q%3=2) (he : q+1=2*m) (i t : ℕ) (ht : t≤m) :
    span (both h q) (i*q) t = part h (i*q) 2 t := by
  apply sum_congr rfl
  intro v hv
  have lt := lt_of_lt_of_le (mem_range.mp hv) ht
  rw [both_eq hq he (by omega : v<q), if_pos lt]

theorem next_bits (hh : 3 ∣ h) (hm : h ∣ m) (hq : q%3=2) (he : q+1=2*m)
    (i t : ℕ) (ht : m+t≤q) :
    span (both h q) (i*q+m) t = part h (i*q) 0 t := by
  apply sum_congr rfl
  intro v hv
  have lt := mem_range.mp hv
  have d := Nat.dvd_iff_mod_eq_zero.mp (hh.trans hm)
  rw [add_assoc, both_eq hq he (by omega : m+v<q), if_neg (by omega : ¬m+v<m),
    pick, pick, show (m+v)%3=v%3 by omega, show i*q+(m+v)=i*q+v+m by omega,
    unit_shift hm]

structure Setup (h s m q : ℕ) : Prop where
  hs : 2<s
  hs3 : ¬ 3 ∣ s
  fac : h=3*s
  mult : h ∣ m
  shape : q+1=2*m

variable (u : Setup h s m q)
include u

theorem three : 3 ∣ h := u.fac ▸ dvd_mul_right 3 s
theorem qmod : q%3=2 := by
  have := Nat.dvd_iff_mod_eq_zero.mp ((three u).trans u.mult)
  have e := u.shape
  omega

theorem first_zero (i : ℕ) :
    span (both h q) (i*q) m = 0 := by
  rw [first_bits (qmod u) u.shape i m le_rfl, part_full u.hs u.hs3 u.fac u.mult _ _ (by decide)]

theorem shorten (z c : ℕ) (hc : c≤1) :
    part h z c (m-1) = 0 := by
  have d := Nat.dvd_iff_mod_eq_zero.mp ((three u).trans u.mult)
  have e := u.shape
  have g := part_full u.hs u.hs3 u.fac u.mult z c (by omega)
  unfold part at *
  conv at g => lhs; arg 1; rw [show m=m-1+1 by omega]
  rw [sum_range_succ, pick, if_neg (by omega : (m-1)%3≠c), add_zero] at g
  exact g

theorem whole (i : ℕ) :
    span (both h q) (i*q) q = 0 ∧ span (levelNeg h q) (i*q) q = 0 := by
  have e := u.shape
  have en : q = m+(m-1) := by omega
  constructor
  · have g := split_span (both h q) (i*q) m (m-1)
    rw [← en, first_zero u, next_bits (three u) u.mult (qmod u) e i (m-1)
      (by omega), shorten u _ _ (by decide), zero_add] at g
    exact g
  · rw [half_bits (three u) (qmod u) i q le_rfl]
    have g := part_add (three u) u.mult (i*q) 1 (m-1)
    rw [← en, part_full u.hs u.hs3 u.fac u.mult _ _ (by decide), shorten u _ _ le_rfl, zero_add] at g
    exact g

theorem old_count (i : ℕ) :
    span (unitAt h) (i*q) q = unitAt h (i+1) := by
  have e := u.shape
  have d : h ∣ q+1 := e.symm ▸ dvd_mul_of_dvd_right u.mult 2
  have cop : h.Coprime q := by
    have k := Nat.dvd_trans (Nat.gcd_dvd_left h q) d
    have l := (Nat.dvd_add_right (Nat.gcd_dvd_right h q)).mp k
    exact Nat.dvd_one.mp l
  have z := full (by have := u.fac; have := u.hs; omega : 2<h) d (i*q)
  rw [split_span] at z
  have g : span (unitAt h) (i*q+q) 1 = unitAt h (i+1) := by
    simp [span, ← Nat.succ_mul]
    unfold unitAt
    by_cases w : h.Coprime (i+1)
    · rw [if_pos (Nat.coprime_mul_iff_right.mpr ⟨w,cop⟩), if_pos w]
    · rw [if_neg (fun f => w (Nat.coprime_mul_iff_right.mp f).1), if_neg w]
  rw [g] at z
  exact add_right_cancel (z.trans (twice _).symm)

theorem finished (i : ℕ) :
    span (both h q) 0 (i*q) = 0 ∧ span (levelNeg h q) 0 (i*q) = 0 ∧
    span (unitAt h) 0 (i*q) = C h i := by
  induction i with
  | zero =>
    have h2 : 2<h := by have := u.fac; have := u.hs; omega
    have hh : ¬ h.Coprime 0 := by simp; omega
    simp [span, C, through]
    simp [unitAt, hh]
  | succ i ih =>
    have k : C h (i+1) = C h i + unitAt h (i+1) := by
      unfold C through
      rw [sum_range_succ]
    rw [Nat.succ_mul, split_span, split_span (levelNeg h q), split_span (unitAt h),
      zero_add (i*q), (whole u i).1, (whole u i).2, old_count u, k, ih.1, ih.2.1, ih.2.2]
    simp

theorem last (i t : ℕ) (ht : t≤q)
    (mass : span (unitAt h) (i*q) t = 1)
    (lev : span (levelNeg h q) (i*q) t = 1) :
    span (both h q) (i*q) t = 0 := by
  have hh := three u
  rw [half_bits hh (qmod u) i t ht] at lev
  by_cases lt : t≤m
  · rw [first_bits (qmod u) u.shape i t lt]
    exact (odd_part hh mass lev).2
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (by omega : m≤t)
  rw [part_add hh u.mult, part_full u.hs u.hs3 u.fac u.mult _ _ (by decide), zero_add] at lev
  have h2 : 2<h := by have := u.fac; have := u.hs; omega
  rw [split_span, full h2 u.mult, zero_add] at mass
  have e : span (unitAt h) (i*q+m) b = span (unitAt h) (i*q) b := by
    apply sum_congr rfl
    intro v _
    rw [show i*q+m+v=i*q+v+m by omega, unit_shift u.mult]
  rw [e] at mass
  rw [split_span, first_zero u, zero_add, next_bits hh u.mult (qmod u) u.shape i b ht]
  exact (odd_part hh mass lev).1

theorem all_cuts (K : ℕ) (mass : C h K + C h (K/q) = 1)
    (lev : pairedTest h q K (2*q+1) = 1) :
    qTest h q K (q+2) + qTest h q K ((5*q+2)/3) = 0 := by
  let i := K/q
  let t := K%q+1
  have hq : 0<q := by have := qmod u; omega
  have ht : t≤q := Nat.mod_lt K hq
  have size : K+1=i*q+t := by
    have e := Nat.mod_add_div K q
    unfold i t
    rw [Nat.mul_comm (K/q)]
    omega
  have H := finished u i
  have f (g : ℕ → Bit) : (∑ v ∈ range (K+1), g v) =
      span g 0 (i*q) + span g (i*q) t := by
    have key := split_span g 0 (i*q) t
    rw [zero_add (i*q)] at key
    rw [← key, ← size]
    simp [span]
  change (∑ j ∈ range (K+1), unitAt h j) + C h i = 1 at mass
  rw [f, H.2.2, add_comm (C h i), add_assoc, twice, add_zero] at mass
  change (∑ j ∈ range (K+1), levelNeg h q j) = 1 at lev
  rw [f, H.2.1, zero_add] at lev
  unfold qTest
  rw [← sum_add_distrib]
  simp only [← mul_add, ← Nat.cast_add]
  change (∑ j ∈ range (K+1), both h q j) = 0
  rw [f, H.1, zero_add]
  exact last u i t ht mass lev

omit u in
/-- Directly at the three prescribed character tests. -/
theorem three_targets {D : ℕ} (hs : 2<s) (hs3 : ¬ 3 ∣ s) (he : h=3*s)
    (hq : q+1=2*D*h) (K : ℕ) (mass : C h K + C h (K/q) = 1)
    (lev : pairedTest h q K (2*q+1) = 1)
    (target : qTest h q K (q+2) + qTest h q K ((5*q+2)/3) = 1) : False := by
  have w : Setup h s (D*h) q := ⟨hs, hs3, he, dvd_mul_left h D, by rw [hq, Nat.mul_assoc]⟩
  exact zero_ne_one ((all_cuts w K mass lev).symm.trans target)

#print axioms one_period
#print axioms odd_part
#print axioms level_eq
#print axioms both_eq
#print axioms whole
#print axioms last
#print axioms all_cuts
#print axioms three_targets

end FirstPrimes.ReturnBlocks.Missing
