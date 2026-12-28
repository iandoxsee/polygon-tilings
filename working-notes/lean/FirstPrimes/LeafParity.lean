import FirstPrimes.DirectMove

/-! One-level parity. At a unit pair normalize the second coordinate,
pair opposite residues, and sum 1 through (v-1)/2. Nonunit pairs
reduce by successively stripping common factors with the level. -/
namespace FirstPrimes.LeafParity
open FirstPrimes.SawMove FirstPrimes.TripleLift FirstPrimes.TransferBits
open FirstPrimes.ReducedOrder FirstPrimes.DirectMove Finset

variable {v : ℕ} [NeZero v]

def a (x : ZMod v) : ℚ := A ((x.val : ℚ)/v)

theorem eval {x : ZMod v} (h : x ≠ 0) : a x = (x.val : ℚ)/v - 1/2 := by
  have hv : (0 : ℚ) < v := by exact_mod_cast NeZero.pos v
  have hx : (0 : ℚ) < x.val := by exact_mod_cast ZMod.val_pos.mpr h
  have he : (x.val : ℚ)/v < 1 := by
    rw [div_lt_iff₀ hv,one_mul]
    exact_mod_cast x.val_lt
  rw [a,A,Int.fract_eq_self.mpr ⟨by positivity,he⟩,
    if_neg (show (x.val : ℚ)/v ≠ 0 by positivity),add_zero]

theorem neg (x : ZMod v) : a (-x) = -a x := by
  by_cases h : x = 0
  · simp [h,a,A]
  letI : NeZero x := ⟨h⟩
  have hv : (0 : ℚ) < v := by exact_mod_cast NeZero.pos v
  rw [eval (neg_ne_zero.mpr h),eval h,ZMod.val_neg_of_ne_zero,Nat.cast_sub x.val_lt.le]
  field_simp
  ring_nf

def term (u i : ZMod v) : ℚ := a (u*i)*(a i - a (2*i))

theorem pair (u : ZMod v) (m : ℕ) (eq : v = 2*m+1) :
    ∑ i : ZMod v, term u i = 2 * ∑ j ∈ range m, term u (j+1 : ℕ) := by
  let F (i : ℕ) := term u i
  have sym (i : ℕ) (hi : i < m) : F (m+(m-1-i)+1) = F (i+1) := by
    have h : ((↑(m+(m-1-i)+1) : ZMod v)) = -↑(i+1 : ℕ) := by
      rw [eq_neg_iff_add_eq_zero,← Nat.cast_add,show m+(m-1-i)+1+(i+1)=v by omega,
        ZMod.natCast_self]
    unfold F term
    rw [h,mul_neg,mul_neg,neg,neg,neg]
    ring
  have hz : F 0 = 0 := by simp [F,term]
  have l : ∑ i : ZMod v, F i.val = ∑ i : ZMod v, term u i := by
    simp only [F,ZMod.natCast_zmod_val]
  rw [← l, sum_val v F]
  have hv : v = m+m+1 := by omega
  conv_lhs => arg 1; rw [hv]
  rw [sum_range_succ',hz,add_zero,sum_range_add,← sum_range_reflect (fun i => F (m+i+1)) m,
    sum_congr rfl (fun i hi => sym i (mem_range.mp hi)), two_mul]

theorem single {k : ℕ} (odd : Odd k) (dvd : v ∣ k) {u : ZMod v} (hu : IsUnit u)
    (i : ℕ) (hi : 0 < i) (lt : 2*i < v) :
    ∃ t : ℤ, 2*k*v*term u i = ((i + 2*t : ℤ) : ℚ) := by
  have hi' : i < v := by omega
  have h1 : ((i : ZMod v)).val = i := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hi']
  have h2 : (2*(i : ZMod v)).val = 2*i := by
    rw [← Nat.cast_ofNat,← Nat.cast_mul,ZMod.val_natCast,Nat.mod_eq_of_lt lt]
  have nz : (i : ZMod v) ≠ 0 := ZMod.val_pos.mp (h1.symm ▸ hi)
  have nz' : 2*(i : ZMod v) ≠ 0 := ZMod.val_pos.mp (by rw [h2];omega)
  have nu : u*(i : ZMod v) ≠ 0 := mt hu.mul_right_eq_zero.mp nz
  have hv : (0 : ℚ) < v := by exact_mod_cast NeZero.pos v
  obtain ⟨r,hr⟩ := odd
  obtain ⟨q,hq⟩ := dvd
  refine ⟨(r:ℤ)*i - q*((u*(i : ZMod v)).val:ℤ)*i,?_⟩
  rw [term,eval nu,eval nz,eval nz',h1,h2]
  have e1 : (k:ℚ) = 2*r+1 := by exact_mod_cast hr
  have e2 : (k:ℚ) = v*q := by exact_mod_cast hq
  push_cast
  field_simp
  linear_combination 2*(i:ℚ)*v*e1 - 4*((u*(i:ZMod v)).val:ℚ)*i*e2

theorem triangle (m : ℕ) :
    ∃ t : ℤ, (∑ i ∈ range m, ((i:ℤ)+1)) = eps (2*m+1) + 2*t := by
  have e : 2*(∑ i ∈ range m, ((i:ℤ)+1)) = (m:ℤ)*(m+1) := by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,Nat.cast_succ,mul_add,ih]
      ring
  have b : 2 ∣ (∑ i ∈ range m, ((i:ℤ)+1)) - eps (2*m+1) := by
    have h : (m%4) = 0 ∨ (m%4) = 1 ∨ (m%4) = 2 ∨ (m%4) = 3 := by omega
    have hmod : ((m:ℤ)*(m+1))%4 = (m%4:ℕ)*(((m+1)%4:ℕ):ℤ)%4 := by
      rw [Int.mul_emod]
      push_cast
      rfl
    unfold eps
    rcases h with h|h|h|h <;> rw [h, show (m+1)%4 = (m%4+1)%4 by omega,h] at hmod <;>
      norm_num at hmod <;> split <;> omega
  obtain ⟨t,ht⟩ := b
  exact ⟨t,by omega⟩

theorem unit_sum {k : ℕ} (odd : Odd k) (dvd : v ∣ k)
    {u : ZMod v} (hu : IsUnit u) :
    ∃ t : ℤ, (k:ℚ)*v*(∑ i : ZMod v, term u i) = ((eps v + 2*t : ℤ) : ℚ) := by
  obtain ⟨m,eq⟩ := Odd.of_dvd_nat odd dvd
  have all (i : ℕ) : ∃ t : ℤ, i ∈ range m →
      2*k*v*term u (i+1:ℕ) = ((↑(i+1:ℕ) + 2*t : ℤ) : ℚ) := by
    by_cases hi : i ∈ range m
    · obtain ⟨t,ht⟩ := single odd dvd hu (i+1) (by omega) (by rw [mem_range] at hi;omega)
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h => False.elim (hi h)⟩
  choose f hf using all
  obtain ⟨b,hb⟩ := triangle m
  refine ⟨b+∑ i ∈ range m, f i, ?_⟩
  rw [pair u m eq,← mul_assoc,mul_comm _ (2:ℚ),← mul_assoc, mul_sum,
      sum_congr rfl hf,← Int.cast_sum, sum_add_distrib,← mul_sum]
  simp only [Nat.cast_add,Nat.cast_one,hb,← eq]
  ring_nf

theorem units {k : ℕ} (odd : Odd k) (dvd : v ∣ k)
    (c d : ℤ) (hc : IsUnit (c : ZMod v)) (hd : IsUnit (d : ZMod v)) :
    ∃ t : ℤ, scaled k v c d = ((eps v + 2*t : ℤ) : ℚ) := by
  let u : ZMod v := c * (↑(hd.unit⁻¹) : ZMod v)
  have hu : IsUnit u := hc.mul (hd.unit⁻¹).isUnit
  have eu : u * d = (c : ZMod v) := by
    unfold u
    rw [mul_assoc,show (↑(hd.unit⁻¹) : ZMod v) * d = 1 from hd.unit.inv_val,mul_one]
  obtain ⟨t,ht⟩ := unit_sum odd dvd hu
  refine ⟨t,?_⟩
  rw [← ht,scaled,zm,zm,← mul_sub,← sum_sub_distrib,← mul_assoc]
  congr 1
  refine Fintype.sum_equiv (Units.mulLeft hd.unit) _ _ ?_
  intro i
  change _ = term u ((d:ZMod v)*i)
  rw [term,← mul_assoc u,eu,← mul_assoc (2 : ZMod v),Int.cast_mul,Int.cast_ofNat]
  unfold a
  rw [mul_sub]

/-- No common prime divisor of the two entries and the level. -/
def Prim (v : ℕ) (c d : ℤ) := ∀ p : ℕ, p.Prime → p ∣ v →
    (p:ℤ) ∣ c → (p:ℤ) ∣ d → False

theorem unit_cast {v : ℕ} {c : ℤ} (hc : c.natAbs.Coprime v) :
    IsUnit (c : ZMod v) := by
  have h := (ZMod.isUnit_iff_coprime c.natAbs v).mpr hc
  rcases le_total 0 c with hn|hn
  · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg hn] at h
    exact h
  · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos hn,Int.cast_neg] at h
    simpa using h.neg

private theorem propagate {k w p : ℕ} (po : Odd p)
    (wp : 0 < w) (pp : 0 < p) {c d x y : ℤ}
    (prod : c*d = p*(x*y))
    (scale : scaled k (p*w) c d = p*scaled k w x y)
    (lower : ∃ t : ℤ, scaled k w x y = ((eps (R w (x*y).natAbs) + 2*t : ℤ) : ℚ)) :
    ∃ t : ℤ, scaled k (p*w) c d =
      ((eps (R (p*w) (c*d).natAbs) + 2*t : ℤ) : ℚ) := by
  obtain ⟨t,ht⟩ := lower
  obtain ⟨n,hn⟩ := po
  refine ⟨(n:ℤ)*eps (R w (x*y).natAbs) + p*t,?_⟩
  rw [scale,ht,prod,Int.natAbs_mul (p:ℤ) (x*y),Int.natAbs_natCast, reduce pp wp rfl,hn]
  push_cast
  ring

theorem level {k : ℕ} (odd : Odd k) (v : ℕ) (hv : 0 < v) (dvd : v ∣ k)
    (c d : ℤ) (pr : Prim v c d) :
    ∃ t : ℤ, scaled k v c d = ((eps (R v (c*d).natAbs) + 2*t : ℤ) : ℚ) := by
  induction v using Nat.strong_induction_on generalizing c d with
  | h v ih =>
    by_cases cop : (c*d).natAbs.Coprime v
    · letI : NeZero v := ⟨hv.ne'⟩
      rw [R,cop.symm.gcd_eq_one,Nat.div_one]
      rw [Int.natAbs_mul,Nat.coprime_mul_iff_left] at cop
      exact units odd dvd c d (unit_cast cop.1) (unit_cast cop.2)
    obtain ⟨p,hp,hm,hv'⟩ := Nat.Prime.not_coprime_iff_dvd.mp cop
    haveI : Fact p.Prime := ⟨hp⟩
    have ho := Odd.of_dvd_nat odd (dvd_trans hv' dvd)
    obtain ⟨w,rfl⟩ := hv'
    have wp : 0 < w := Nat.pos_of_mul_pos_left hv
    have lt : w < p*w := by nlinarith [hp.two_le]
    have wd : w ∣ k := dvd_trans (dvd_mul_left _ _) dvd

    rw [Int.natAbs_mul,hp.dvd_mul,← Int.natCast_dvd,← Int.natCast_dvd] at hm
    rcases hm with hc|hd
    · have hd : (d : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact pr p hp (dvd_mul_right _ _) hc
      obtain ⟨x,rfl⟩ := hc
      have pri : Prim w x d := by
        intro q hq h1 h2 h3
        exact pr q hq (dvd_mul_of_dvd_right h1 p) (dvd_mul_of_dvd_right h2 _) h3
      refine propagate ho wp hp.pos (by ring) ?_ (ih w lt wp wd x d pri)
      have two : (2 : ZMod p) ≠ 0 := by
        have hn : ¬ p ∣ 2 := by
          rw [Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]
          rintro rfl
          exact absurd ho (by decide)
        simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hn
      unfold scaled
      rw [symmetry _ _ d,symmetry _ _ (2*d),lift p w wp d x hd, lift p w wp (2*d) x
        (by rw [Int.cast_mul,Int.cast_ofNat]; exact mul_ne_zero two hd),
        symmetry w d x,symmetry w (2*d) x]
      ring
    · have hc : (c : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact fun h => pr p hp (dvd_mul_right _ _) h hd
      obtain ⟨y,rfl⟩ := hd
      have pri : Prim w c y := by
        intro q hq h1 h2 h3
        exact pr q hq (dvd_mul_of_dvd_right h1 p) h2 (dvd_mul_of_dvd_right h3 _)
      refine propagate ho wp hp.pos (by ring) ?_ (ih w lt wp wd c y pri)
      unfold scaled
      rw [show 2*(p*y) = (p:ℤ)*(2*y) by ring,lift p w wp c y hc,lift p w wp c (2*y) hc]
      ring

theorem leaf {k : ℕ} {c d : ℤ} (odd : Odd k) (pr : Prim k c d) : Leaf k c d := by
  intro v hv dvd
  exact level odd v hv dvd c d (fun p hp pv => pr p hp (dvd_trans pv dvd))


theorem one (k : ℕ) (c : ℤ) : Prim k c 1 := by
  intro p hp _ _ h
  exact hp.not_dvd_one (by simpa using Int.natCast_dvd.mp h)

theorem three (k : ℕ) {c : ℤ} (hc : (c : ZMod 3) ≠ 0) : Prim k c 3 := by
  intro p hp _ h h'
  have hd : p ∣ 3 := by simpa using Int.natCast_dvd.mp h'
  have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hd
  subst p
  exact hc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)

/-- Both transfer laws on the actual sawtooth sums. -/
theorem adjoined {k : ℕ} {ps : List ℕ} {c : ℤ} (l : Level k ps)
    (no : ¬ 3 ∣ k) (hc : (c : ZMod 3) ≠ 0) :
    j (3*k) (3::ps) c 3 = w k ps c 1 + w k ps c 3 :=
  TransferBits.adjoined l no hc (leaf l.odd (one _ _)) (leaf l.odd (three _ hc))
    (leaf ((by decide : Odd 3).mul l.odd) (three _ hc))

theorem paired {k : ℕ} {ps : List ℕ} {c : ℤ} (l : Level k ps)
    (upper : Level (3*k) ps) (div : 3 ∣ k) (hc : (c : ZMod 3) ≠ 0) :
    j (3*k) ps c 1 + j k ps c 1 = w (3*k) ps c 1 + w (3*k) ps c 3 :=
  TransferBits.paired l upper div hc (leaf upper.odd (one _ _))
    (leaf upper.odd (three _ hc)) (leaf l.odd (one _ _))

/-- Equation (4), requiring only the level data and arithmetic hypotheses. -/
theorem move (p L : ℕ) [Fact p.Prime] (cop : p.Coprime L)
    (c d t : ℤ) (hc : (c : ZMod p) ≠ 0) (hd : (d : ZMod p) ≠ 0)
    (ht : (p : ZMod L)*t = c) {ps : List ℕ} (l : Level (p*L) (p::ps))
    (pr : Prim (p*L) c (p*d)) :
    j (p*L) (p::ps) c (p*d) = j (p*L) (p::ps) (p*t) d := by
  apply DirectMove.move p L cop c d t hc hd ht l (leaf l.odd pr)
  apply leaf l.odd
  intro q hq dq h1 h2
  have ne : q ≠ p := by
    rintro rfl
    exact hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2)
  have qL := (hq.dvd_mul.mp dq).resolve_left (mt
    (Nat.prime_dvd_prime_iff_eq hq (Fact.out : Nat.Prime p)).mp ne)
  have dv : (L:ℤ) ∣ c - (p:ℤ)*t := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub,Int.cast_mul,Int.cast_natCast,ht]
  have dg := dvd_trans (Int.natCast_dvd_natCast.mpr qL) dv
  apply pr q hq dq _ (dvd_mul_of_dvd_right h2 _)
  simpa using dvd_add dg h1

end FirstPrimes.LeafParity
