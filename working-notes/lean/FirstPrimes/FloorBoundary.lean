import FirstPrimes.SieveInterval

namespace FirstPrimes.FloorBoundary
open FirstPrimes.SawMove FirstPrimes.IntervalSum FirstPrimes.SieveInterval FirstPrimes.LeafParity
open FirstPrimes.TransferBits FirstPrimes.MobiusParity FirstPrimes.VanishingBridge
open FirstPrimes.Adjacent Finset

def Full (k : ℕ) (ps : List ℕ) := ∀ p : ℕ, p.Prime → p ∣ k → p ∈ ps
def indices (k : ℕ) := (range k).filter (fun i => k.Coprime i ∧ window k i)
def J (k : ℕ) (x : ℤ) : Bit :=
  ((∑ i ∈ indices k, ⌊x * (i/(k:ℚ))⌋ : ℤ) : Bit)
def weight (k : ℕ) (ps : List ℕ) (x : ℤ) :=
  (total k ps x 3 1 - 3*total k ps x 1 1)/2

variable {k : ℕ} {ps : List ℕ} {x : ℤ}

theorem exact_weight (l : Level k ps) (hx : x%3 ≠ 0) :
    (weight k ps x : Bit) = boundary k ps x ∧
    (weight k ps x : ℚ) = (k:ℚ)^2*sift k ps x := by
  have pr := three k (c:=x) (by rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.dvd_iff_emod_eq_zero];exact hx)
  have h : 2 ∣ total k ps x 3 1 := (TransferBits.integral l (leaf l.odd pr)).2
  have g : 2 ∣ total k ps x 1 1 := (TransferBits.integral l (leaf l.odd (one k x))).2
  have e : 2*weight k ps x = total k ps x 3 1 - 3*total k ps x 1 1 := by unfold weight;omega
  constructor
  · change (weight k ps x : Bit) = ↑(total k ps x 1 1 / 2) + ↑(total k ps x 3 1 / 2)
    rw [← Int.cast_add,← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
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

theorem regular (hk : 0 < k) (hx : ¬ (k:ℤ) ∣ x) (i : ℕ) (co : k.Coprime i) :
    IntervalSum.val k x i = x*(i/(k:ℚ)) - ⌊x*(i/(k:ℚ))⌋ - 1/2 := by
  have nz : Int.fract (x*(i/(k:ℚ))) ≠ 0 := by
    intro h
    obtain ⟨_,_,m,hm⟩ := Int.fract_eq_iff.mp h
    have hp : (0:ℚ) < k := by exact_mod_cast hk
    have d : (k:ℤ) ∣ x*i := by
      refine ⟨m,?_⟩
      apply Int.cast_injective (α:=ℚ)
      push_cast
      field_simp at hm
      linarith
    rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at d
    exact hx (Int.natCast_dvd.mpr (co.dvd_of_dvd_mul_right d))
  rw [IntervalSum.val,A,if_neg nz,add_zero,Int.fract]

theorem at_one (hk : 0 < k) (i : ℕ) (hi : i ∈ indices k) :
    IntervalSum.val k 1 i = i/(k:ℚ) - 1/2 := by
  obtain ⟨hl,_,hw⟩ := mem_filter.mp hi
  have pos : (0:ℚ) < k := by exact_mod_cast hk
  have hn : (0:ℚ) < i := by unfold window at hw;exact_mod_cast (show 0 < i by omega)
  have ht : (i:ℚ)/k < 1 := by rw [div_lt_iff₀ pos,one_mul];exact_mod_cast mem_range.mp hl
  rw [IntervalSum.val,Int.cast_one,one_mul,A,Int.fract_eq_self.mpr ⟨by positivity,ht⟩,
    if_neg (by positivity : (i:ℚ)/k ≠ 0),add_zero]

theorem formula (l : Level k ps) (full : Full k ps) (hx : x%3 ≠ 0)
    (odd : Odd x) (nd : ¬ (k:ℤ) ∣ x) :
    boundary k ps x = J k x + boundary k ps 1 := by
  obtain ⟨ex,h⟩ := exact_weight l hx
  obtain ⟨e1,g⟩ := exact_weight l (x:=1) (by decide)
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

end FirstPrimes.FloorBoundary
