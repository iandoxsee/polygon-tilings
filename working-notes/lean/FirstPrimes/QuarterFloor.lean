import FirstPrimes.QuarterLaw

/-! The upper quarter in terms of the weighted centered sum. -/
namespace FirstPrimes.QuarterFloor
open FirstPrimes.SawMove FirstPrimes.Centered FirstPrimes.TripleLift Finset
open FirstPrimes.LeafParity FirstPrimes.TransferBits FirstPrimes.MobiusParity
open FirstPrimes.Adjacent
open FirstPrimes.IntervalSum (val unique reflect)
open FirstPrimes.SieveInterval (total away)
open FirstPrimes.FloorBoundary (Full regular)

def window (v i : ℕ) := v < 4*i ∧ 2*i < v
instance (v i : ℕ) : Decidable (window v i) := by unfold window; infer_instance

def strip (v : ℕ) (x : ℤ) (i : ℕ) : ℚ := if window v i then val v x i else 0

theorem mask (v i : ℕ) (odd : Odd v) (lt : i < v) :
    2*u (i/(v:ℚ))-u (2*(i/(v:ℚ))) =
      (if window v i then 1 else 0) - (if window v (v-i) then 1 else 0) := by
  have h1 := half v odd 1 i
  have h2 := half v odd 2 i
  norm_num at h1 h2
  have pos : (0:ℚ) < v := by exact_mod_cast (show 0 < v by omega)
  have low : (0:ℚ) ≤ i/v := by positivity
  have top : (i:ℚ)/v < 1 := (div_lt_iff₀ pos).mpr (by rw [one_mul];exact_mod_cast lt)
  obtain ⟨m,hm⟩ := odd
  unfold window
  rcases lt_or_ge (4*i) v with a|a
  · have l : 4*((i:ℚ)/v) < 1 := by rw [← mul_div_assoc,div_lt_iff₀ pos,one_mul];exact_mod_cast a
    rw [unique _ (i/(v:ℚ)) 0 (by simp) h1 (by linarith) (by linarith),
        unique _ (2*(i/(v:ℚ))) 0 (by simp) h2 (by linarith) (by linarith),if_neg (by omega),if_neg (by omega)]
    ring
  have a' : 1 < 4*((i:ℚ)/v) := by
    rw [← mul_div_assoc,lt_div_iff₀ pos,one_mul]; exact_mod_cast (show v < 4*i by omega)
  rcases lt_or_ge (2*i) v with b|b
  · have l : 2*((i:ℚ)/v) < 1 := by rw [← mul_div_assoc,div_lt_iff₀ pos,one_mul];exact_mod_cast b
    rw [unique _ (i/(v:ℚ)) 0 (by simp) h1 (by linarith) (by linarith),
        unique _ (2*(i/(v:ℚ))-1) 1 (by simp) h2 (by linarith) (by linarith),
        if_pos (by omega),if_neg (by omega)]
    ring
  have b' : 1 < 2*((i:ℚ)/v) := by
    rw [← mul_div_assoc,lt_div_iff₀ pos,one_mul]; exact_mod_cast (show v < 2*i by omega)
  rw [unique _ (i/(v:ℚ)-1) 1 (by simp) h1 (by linarith) (by linarith),if_neg (by omega)]
  rcases lt_or_ge (4*i) (3*v) with c|c
  · have l : 4*((i:ℚ)/v) < 3 := by rw [← mul_div_assoc,div_lt_iff₀ pos];exact_mod_cast c
    rw [unique _ (2*(i/(v:ℚ))-1) 1 (by norm_num) h2 (by linarith) (by linarith),if_pos (by omega)]
    ring
  have l : 3 < 4*((i:ℚ)/v) := by
    rw [← mul_div_assoc,lt_div_iff₀ pos];exact_mod_cast (show 3*v < 4*i by omega)
  rw [unique _ (2*(i/(v:ℚ))-2) 2 (by norm_num) h2 (by linarith) (by linarith),if_neg (by omega)]
  ring


theorem single (v : ℕ) (odd : Odd v) (x : ℤ) :
    delta v x 2 - 2*delta v x 1 = 2*v*∑ i ∈ range v, strip v x i := by
  have eq (i : ℕ) (hi : i ∈ range v) :
      val v x i * (2*u (i/(v:ℚ))-u (2*(i/(v:ℚ)))) = strip v x i + strip v x (v-i) := by
    rw [mask v i odd (mem_range.mp hi),strip,strip,reflect _ _ _ (mem_range.mp hi)]
    split_ifs <;> ring
  have e := sum_congr rfl eq
  have hz : strip v x 0 = 0 := by simp [strip,window]
  have hv : strip v x v = 0 := by simp [strip,window];omega
  have reflection : ∑ i ∈ range v, strip v x (v-i) = ∑ i ∈ range v, strip v x i := by
    have g := sum_range_reflect (strip v x) (v+1)
    simp only [Nat.add_sub_cancel, sum_range_succ, tsub_self,hz,hv,add_zero] at g
    exact g
  rw [sum_add_distrib,reflection] at e
  simp only [IntervalSum.val,u,mul_sub] at e
  unfold delta D
  simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_one,one_mul,mul_assoc]
  simp only [mul_left_comm (A _) (2:ℚ), sum_sub_distrib,← mul_sum] at e
  linear_combination (v:ℚ)*e


def sift (v : ℕ) (ps : List ℕ) (x : ℤ) :=
  ∑ i ∈ range v with ps.prod.Coprime i, strip v x i

theorem split_prime (p v : ℕ) (ps : List ℕ) (hp : p.Prime)
    (co : ps.prod.Coprime p) (x : ℤ) :
    sift (p*v) (p::ps) x = sift (p*v) ps x - sift v ps x := by
  have mult : (∑ i ∈ range v with ps.prod.Coprime i, strip v x i) =
      ∑ j ∈ range (p*v) with p ∣ j ∧ ps.prod.Coprime j, strip (p*v) x j := by
    refine sum_bij (fun i _ => p*i) ?_ ?_ ?_ ?_
    · simp only [mem_filter,mem_range,Nat.mul_lt_mul_left hp.pos,Nat.coprime_mul_iff_right,
        true_and,dvd_mul_right]
      exact fun _ h => ⟨h.1,co,h.2⟩
    · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he
    · intro j hj
      obtain ⟨hl,⟨i,rfl⟩,hi⟩ := mem_filter.mp hj
      exact ⟨i,mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_left hp.pos).mp (mem_range.mp hl)),
         (Nat.coprime_mul_iff_right.mp hi).2⟩,rfl⟩
    · intro i _
      have w : window (p*v) (p*i) ↔ window v i := by
        unfold window
        rw [mul_left_comm 4 p,mul_left_comm 2 p,Nat.mul_lt_mul_left hp.pos,Nat.mul_lt_mul_left hp.pos]
      simp only [strip,w,IntervalSum.val,Nat.cast_mul,mul_div_mul_left _ _ (by exact_mod_cast hp.ne_zero : (p:ℚ) ≠ 0)]
  unfold sift
  rw [mult,sum_filter,sum_filter,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [List.prod_cons,Nat.coprime_mul_iff_left,hp.coprime_iff_not_dvd]
  by_cases h : p ∣ i <;> simp [h]

variable {k : ℕ} {ps : List ℕ} {x : ℤ}

theorem exact_sum (hk : 0 < k) (odd : Odd k) (h : Prim k x 2)
    (hp : ∀ p ∈ ps, Nat.Prime p) (nd : ps.Nodup) (v : ℕ) (z : ℤ)
    (eq : (k:ℤ) = z*v) (dvd : ps.prod ∣ v) :
    ((total k ps x 2 z - 2*total k ps x 1 z : ℤ) : ℚ) = 2*(k:ℚ)^2*sift v ps x := by
  induction ps generalizing z v with
  | nil =>
    have hv : 0 < v := by by_contra! hn;rw [show v=0 by omega] at eq;simp at eq;omega
    have vd : v ∣ k := Int.natCast_dvd_natCast.mp (eq ▸ dvd_mul_left _ _)
    have e : (k : ℚ) = z*v := by exact_mod_cast eq
    simp only [total,primes,List.map_nil,alt,weighted,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      values hk (leaf odd h) z v hv eq,values hk (leaf odd (one k x)) z v hv eq,
      sift,List.prod_nil]
    rw [show (range v).filter (fun i => Nat.Coprime 1 i) = range v by
      ext i; rw [mem_filter];exact and_iff_left (Nat.coprime_one_left i)]
    change (z:ℚ)*(k*delta v x 2) - 2*(z*(k*delta v x 1)) = _
    rw [e]
    linear_combination (z:ℚ)^2*v*single v (Odd.of_dvd_nat odd vd) x
  | cons p ps ih =>
    obtain ⟨pn,nd'⟩ := List.nodup_cons.mp nd
    have pp := hp p (by simp)
    have hp' : ∀ q ∈ ps, Nat.Prime q := fun q hq => hp q (by simp [hq])
    rw [List.prod_cons] at dvd
    obtain ⟨m,rfl⟩ := dvd
    rw [mul_assoc p]
    let w := ps.prod*m
    have eq' : (k:ℤ) = z*↑(p*w) := by simpa [w,mul_assoc] using eq
    have h0 := ih hp' nd' (p*w) z eq' (dvd_mul_of_dvd_right (dvd_mul_right _ m) p)
    have h1 := ih hp' nd' w (p*z) (by rw [eq',Nat.cast_mul];ring) (dvd_mul_right _ m)
    rw [split_prime _ _ _ pp (away pp pn hp')]
    simp only [total,primes,List.map_cons,alt,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at h0 h1 ⊢
    unfold w at *
    linear_combination h0 - h1


theorem prim_two (l : Level k ps) (a : ℤ) : Prim k a 2 := by
  intro p hp pk _ pt
  have d := Int.natCast_dvd.mp pt
  exact hp.not_dvd_one ((Nat.coprime_two_left.mpr l.odd).gcd_eq_one ▸ Nat.dvd_gcd d pk)

def indices (k : ℕ) := (range k).filter (fun i => k.Coprime i ∧ window k i)
def J (k : ℕ) (x : ℤ) : Bit :=
  ((∑ i ∈ indices k, ⌊x * (i/(k:ℚ))⌋ : ℤ) : Bit)
def weight (k : ℕ) (ps : List ℕ) (x : ℤ) :=
  (total k ps x 2 1 - 2*total k ps x 1 1)/2



theorem exact_weight (l : Level k ps) (x : ℤ) :
    (weight k ps x : Bit) = w k ps x 2 ∧
    (weight k ps x : ℚ) = (k:ℚ)^2*sift k ps x := by
  have pr := prim_two l x
  have h : 2 ∣ total k ps x 2 1 := (TransferBits.integral l (leaf l.odd pr)).2
  have g : 2 ∣ total k ps x 1 1 := (TransferBits.integral l (leaf l.odd (one k x))).2
  have e : 2*weight k ps x = total k ps x 2 1 - 2*total k ps x 1 1 := by unfold weight;omega
  constructor
  · change (weight k ps x : Bit) = ↑(total k ps x 2 1 / 2)
    rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
    omega
  · have r := exact_sum l.pos l.odd pr (fun p h => (l.hp p h).1) l.nd k 1 (by simp) l.dvd
    rw [← e, Int.cast_mul,Int.cast_ofNat] at r
    linarith

theorem units (l : Level k ps) (full : Full k ps) (x : ℤ) :
    sift k ps x = ∑ i ∈ indices k, IntervalSum.val k x i := by
  rw [sift,indices,← filter_filter, sum_filter (window k)]
  have e : (range k).filter (fun i => ps.prod.Coprime i) = (range k).filter (fun i => k.Coprime i) := by
    ext i
    simp only [mem_filter]
    refine and_congr_right fun _ => ⟨fun h => ?_,fun h => h.of_dvd_left l.dvd⟩
    by_contra bad
    obtain ⟨p,hp,pk,pi⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd (List.dvd_prod (full p hp pk)) pi)
  rw [e]
  rfl

theorem at_one (hk : 0 < k) (i : ℕ) (hi : i ∈ indices k) :
    IntervalSum.val k 1 i = i/(k:ℚ) - 1/2 := by
  obtain ⟨hl,_,hw⟩ := mem_filter.mp hi
  have pos : (0:ℚ) < k := by exact_mod_cast hk
  have hn : (0:ℚ) < i := by unfold window at hw;exact_mod_cast (show 0 < i by omega)
  have ht : (i:ℚ)/k < 1 := by rw [div_lt_iff₀ pos,one_mul];exact_mod_cast mem_range.mp hl
  rw [IntervalSum.val,Int.cast_one,one_mul,A,Int.fract_eq_self.mpr ⟨by positivity,ht⟩,
    if_neg (by positivity : (i:ℚ)/k ≠ 0),add_zero]

theorem formula (l : Level k ps) (full : Full k ps)
    (odd : Odd x) (nd : ¬ (k:ℤ) ∣ x) :
    w k ps x 2 = J k x + w k ps 1 2 := by
  obtain ⟨ex,h⟩ := exact_weight l x
  obtain ⟨e1,g⟩ := exact_weight l 1
  rw [units l full] at h g
  have diff : weight k ps x - weight k ps 1 =
      ∑ i ∈ indices k, ((x-1)*k*i-(k:ℤ)^2*⌊x * (i/(k:ℚ))⌋) := by
    apply Int.cast_injective (α:=ℚ)
    rw [Int.cast_sub,h,g,Int.cast_sum,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [regular l.pos nd i (mem_filter.mp hi).2.1,at_one l.pos i hi]
    have pos : (0:ℚ) < k := by exact_mod_cast l.pos
    push_cast
    field_simp
    ring
  have hk : (k:Bit) = 1 := by
    obtain ⟨r,hr⟩ := l.odd
    rw [hr,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,show (2:Bit) = 0 by decide,zero_mul,zero_add]
  have ho : (x:Bit) = 1 := by
    obtain ⟨r,hr⟩ := odd
    rw [hr,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,show (2:Bit) = 0 by decide,zero_mul,zero_add]
  rw [← ex,← e1,← sub_eq_iff_eq_add,← Int.cast_sub,diff,J,Int.cast_sum,Int.cast_sum]
  apply sum_congr rfl
  intro i _
  push_cast
  rw [hk,ho,sub_self,zero_mul,zero_mul,one_pow,one_mul]
  exact (show ∀ a : Bit, 0-a=a by decide) _


open FirstPrimes.ReducedOrder FirstPrimes.VanishingBridge

theorem delta_bit (l : Level k ps) (full : Full k ps) {y : ℤ} (ox : Odd x) (oy : Odd y)
    (hx : ¬ (k:ℤ) ∣ x) (hy : ¬ (k:ℤ) ∣ y) (eq : x.natAbs.gcd k = y.natAbs.gcd k) :
    extendJ k ps x 2 + extendJ k ps y 2 = J k x + J k y := by
  have t : R k (x*2).natAbs = R k (y*2).natAbs := by
    simp only [R,Int.natAbs_mul,show (2:ℤ).natAbs = 2 by rfl]
    rw [mul_comm x.natAbs,mul_comm y.natAbs,Nat.gcd_comm k,Nat.gcd_comm k,
      (Nat.coprime_two_left.mpr l.odd).gcd_mul_left_cancel,
      (Nat.coprime_two_left.mpr l.odd).gcd_mul_left_cancel, eq]
  have e := MobiusParity.cancel (fits l (leaf l.odd (prim_two l x))
      (slope k (x*2).natAbs) (by simp))
    (fits l (leaf l.odd (prim_two l y)) _ (by intro p _;simp only [ReducedOrder.slope,t])) l.len'
  rw [extendJ,extendJ,if_pos (prim_two l x),if_pos (prim_two l y)]
  change j k ps x 2 + j k ps y 2 = w k ps x 2 + w k ps y 2 at e
  rw [e,formula l full ox hx,formula l full oy hy]
  exact (by decide : ∀ a b c : Bit, a+c+(b+c)=a+b) _ _ _

end FirstPrimes.QuarterFloor
