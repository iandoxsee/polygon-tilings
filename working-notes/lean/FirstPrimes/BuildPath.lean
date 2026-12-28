import FirstPrimes.ColumnPath
namespace FirstPrimes.BuildPath
open FirstPrimes.ColumnPath FirstPrimes.LeafParity FirstPrimes.TransferBits
open FirstPrimes.FloorBoundary FirstPrimes.ResidueMoves FirstPrimes.UnitOrbit FirstPrimes.ExceptionalOrbit

def start : Col := (1,0)

variable {K : ℕ}

theorem insert (b a : Col) (bs : List Col) (r : Chain K a bs)
    (hb : 0 ≤ b.2) (ha : 0 < a.2) (e : det b a = 1) :
    ∃ pre : List Col, Chain K b (pre ++ a::bs) := by
  by_cases h : flip a = !(flip b)
  · exact ⟨[],e,h,ha,r⟩
  have f : flip a = flip b := by cases ha' : flip a <;> cases hb' : flip b <;> simp_all
  have o : flip a = true := by
    by_contra bad
    have z : flip b ≠ true := f ▸ bad
    simp only [Ne,ColumnPath.flip,decide_eq_true_eq] at bad z
    have ab : a.1%2=0 := by omega
    have bb : b.1%2=0 := by omega
    have d := congrArg (fun x : ℤ => x%2) e
    change (b.1*a.2-a.1*b.2)%2=1%2 at d
    rw [Int.sub_emod,Int.mul_emod b.1,Int.mul_emod a.1,ab,bb,zero_mul,zero_mul] at d
    norm_num at d
  let c : Col := (a.1+b.1,a.2+b.2)
  have z : flip c = false := by
    have ob := f.symm.trans o
    simp [ColumnPath.flip,c] at o ob ⊢
    omega
  refine ⟨[c],?_,by rw [← f,o,z];rfl,add_pos_of_pos_of_nonneg ha hb,
    ?_,by rw [o,z];rfl,ha,r⟩
  · unfold det at *
    dsimp [c]
    linear_combination e
  · unfold det at *
    dsimp [c]
    linear_combination e

theorem prior (a : Col) (ha : 1 < a.2) (cop : a.1.natAbs.Coprime a.2.toNat) :
    ∃ b : Col, 0 < b.2 ∧ b.2 < a.2 ∧ det b a = 1 := by
  let m := a.2.toNat
  have hm : (m:ℤ) = a.2 := Int.toNat_of_nonneg (by omega)
  letI : NeZero m := ⟨by omega⟩
  let u := (unit_cast cop).unit⁻¹
  let v := (-(u:ZMod m)).val
  have lt : (v:ℤ) < a.2 := by rw [← hm]; exact_mod_cast (-(u:ZMod m)).val_lt
  have e : a.1*(v:ℤ) ≡ -1 [ZMOD (m:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,
      show (v:ZMod m) = -(u:ZMod m) from ZMod.natCast_zmod_val _,mul_neg,
      show (a.1:ZMod m)*u = 1 from (unit_cast cop).unit.val_inv]
    simp
  rw [Int.modEq_iff_dvd,hm] at e
  obtain ⟨n,hn⟩ := e
  have pos : 0 < (v:ℤ) := by
    by_contra! h
    rw [show (v:ℤ)=0 by omega,mul_zero,sub_zero] at hn
    have g : a.2 ∣ (1:ℤ) := dvd_neg.mp ⟨n,hn⟩
    have j := Int.natAbs_dvd_natAbs.mpr g
    rw [Int.natAbs_one,Nat.dvd_one] at j
    omega
  refine ⟨(-n,v),pos,lt,?_⟩
  dsimp [det]
  linear_combination hn

theorem prepend (a : Col) (bs : List Col) (ha : 0 < a.2)
    (cop : a.1.natAbs.Coprime a.2.toNat) (r : Chain K a bs) :
    ∃ pre : List Col, Chain K start (pre ++ a::bs) := by
  by_cases h : a.2 = 1
  · exact insert start a bs r (by decide) ha (by simp [det,start,h])
  obtain ⟨b,hb,lt,e⟩ := prior a (by omega) cop
  obtain ⟨s,t⟩ := insert b a bs r hb.le ha e
  have g : b.1.natAbs.Coprime b.2.toNat := by
    by_contra bad
    obtain ⟨p,hp,d1,d2⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have u := Int.natCast_dvd_natCast.mpr d2
    rw [Int.toNat_of_nonneg hb.le] at u
    have div : (p:ℤ) ∣ det b a := dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr d1) _)
      (dvd_mul_of_dvd_right u _)
    rw [e] at div
    exact hp.not_dvd_one (by simpa using Int.natCast_dvd.mp div)
  obtain ⟨ps,ok⟩ := prepend b _ hb g t
  exact ⟨ps ++ b::s,by simpa using ok⟩
termination_by a.2.toNat
decreasing_by omega

theorem exists_chain (a : Col) (ha : 0 < a.2) (cop : a.1.natAbs.Coprime a.2.toNat)
    (d : (K:ℤ) ∣ a.2) : ∃ pre : List Col, Chain K start (pre ++ [a]) :=
  prepend a [] ha cop d

def changeY (k : ℕ) (ps : List ℕ) (bs : List Col) :=
  Y k ps start bs - Y k ps (half start) (bs.map half)

theorem paired {k : ℕ} {ps : List ℕ}
    (l : Level k ps) (up : Level (3*k) ps) (div : 3 ∣ k)
    (cover : Covers (3*k) ps) (full : Full (3*k) ps) (sign : Invariant (3*k))
    (a : Col) (ha : 0 < a.2) (cop : a.1.natAbs.Coprime a.2.toNat)
    (d : (↑(3*k:ℕ):ℤ) ∣ a.2) :
    ∃ pre : List Col, Chain (3*k) start (pre ++ [a]) ∧ ∃ w : ℤ,
      (↑(3*k:ℕ):ℚ)*(changeY (3*k) ps (pre ++ [a]) - changeY k ps (pre ++ [a])) = 4*(w:ℚ) := by
  obtain ⟨pre,ok⟩ := exists_chain a ha cop d
  refine ⟨pre,ok,?_⟩
  unfold changeY
  rw [← difference _ _ ok,← difference (k:=k) _ _ ok]
  exact PathEight.paired l up div cover full sign _ _ _ (dvd_zero _) (valid _ _ (by decide) ok)

theorem adjoined {k d q : ℕ} [Fact q.Prime] {ps : List ℕ} (l : Level k ps)
    (up : Level (3*k) (3::ps)) (no : ¬ 3 ∣ k) (full : Full k ps) (cover : Covers (3*k) (3::ps))
    (eq : k = d*q) (co : d.Coprime q) (big : 1 < d) (hq : 7 ≤ q)
    (sign : Invariant k ∨ Twist k d q)
    (a : Col) (ha : 0 < a.2) (cop : a.1.natAbs.Coprime a.2.toNat)
    (dv : (↑(3*k:ℕ):ℤ) ∣ a.2) :
    ∃ pre : List Col, Chain (3*k) start (pre ++ [a]) ∧ ∃ w : ℤ,
      (↑(3*k:ℕ):ℚ)*changeY (3*k) (3::ps) (pre ++ [a]) = 4*(w:ℚ) := by
  obtain ⟨pre,ok⟩ := exists_chain a ha cop dv
  refine ⟨pre,ok,?_⟩
  unfold changeY
  rw [← difference _ _ ok]
  exact PathEight.adjoined l up no full cover eq co big hq sign _ _ _ (valid _ _ (by decide) ok)

end FirstPrimes.BuildPath
