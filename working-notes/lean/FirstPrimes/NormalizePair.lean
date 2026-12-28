import FirstPrimes.ResidueMoves

namespace FirstPrimes.NormalizePair
open FirstPrimes.ResidueMoves FirstPrimes.LeafParity FirstPrimes.Adjacent
open FirstPrimes.VanishingBridge FirstPrimes.TransferBits FirstPrimes.FourTerm

variable {k : ℕ} {H : ℤ → ℤ → Bit} {ps : List ℕ}

theorem lift (p L : ℕ) (no : ¬ p ∣ L) (b : ℤ) (div : (p:ℤ) ∣ b) :
    ∃ d : ℤ, ¬ (p:ℤ) ∣ d ∧ b ≡ p*d [ZMOD (↑(p*L:ℕ):ℤ)] := by
  obtain ⟨y,rfl⟩ := div
  by_cases h : (p:ℤ) ∣ y
  · refine ⟨y+L,fun he => no (Int.natCast_dvd_natCast.mp (by simpa using dvd_sub he h)),?_⟩
    rw [Int.modEq_iff_dvd,Nat.cast_mul,mul_add,add_sub_cancel_left]
  · exact ⟨y,h,Int.ModEq.refl _⟩

theorem smaller {p L : ℕ} (hp : p.Prime) (hl : 0 < L) {b d : ℤ}
    (no : ¬ (p:ℤ) ∣ d) (e : b ≡ p*d [ZMOD (↑(p*L:ℕ):ℤ)]) :
    d.natAbs.gcd (p*L) < b.natAbs.gcd (p*L) := by
  have co := hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr no)
  rw [gcd_eq e,Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_mul_left,
    Nat.gcd_comm d.natAbs (p*L),co.gcd_mul_left_cancel,Nat.gcd_comm L]
  exact lt_mul_of_one_lt_left (Nat.gcd_pos_of_pos_right _ hl) hp.one_lt

theorem preserved {p L : ℕ} (cop : p.Coprime L) (a t d : ℤ) (ht : (p:ZMod L)*t = a) :
    (p*t*d).natAbs.gcd (p*L) = (a*(p*d)).natAbs.gcd (p*L) := by
  have h : (p:ℤ)*t ≡ a [ZMOD (L:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,ht]
  have he := gcd_eq (h.mul_right d)
  rw [mul_assoc (p:ℤ),Int.natAbs_mul (p:ℤ),Int.natAbs_natCast,cop.gcd_mul_left_cancel] at he
  rw [mul_assoc (p:ℤ),mul_left_comm a (p:ℤ),Int.natAbs_mul (p:ℤ),
      Int.natAbs_mul (p:ℤ),Int.natAbs_natCast,Nat.gcd_mul_left,Nat.gcd_mul_left,he]

theorem base (hk : 0 < k) (act : Moves k H) (a b r : ℤ) (co : b.natAbs.Coprime k) :
    ∃ t : ℤ, t.natAbs.gcd k = (a*b).natAbs.gcd k ∧ H a (r*b) = H t r := by
  letI : NeZero k := ⟨hk.ne'⟩
  let u := (unit_cast co).unit⁻¹
  let n := (u:ZMod k).val
  have en : (n : ZMod k) = u := ZMod.natCast_zmod_val _
  have cn : n.Coprime k := (ZMod.isUnit_iff_coprime _ _).mp (en.symm ▸ u.isUnit)
  refine ⟨n*a,?_,?_⟩
  · rw [Int.natAbs_mul,Int.natAbs_natCast,cn.gcd_mul_left_cancel,mul_comm a b,
      Int.natAbs_mul,co.gcd_mul_left_cancel]
  rw [← act.scale cn a (r*b)]
  apply act.eq (Int.ModEq.refl _)
  have inv : (u:ZMod k)*b = 1 := (unit_cast co).unit.inv_val
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_mul,Int.cast_natCast,
    en,mul_left_comm,inv,mul_one]

theorem decrease (hk : 0 < k) (three : 3 ∣ k) (act : Moves k H)
    (a b r : ℤ) (pr : Prim k a (r*b)) (hb : ¬ (3:ℤ) ∣ b) (hr : r = 1 ∨ r = 3)
    (fail : ¬ b.natAbs.Coprime k) :
    ∃ x y : ℤ, y.natAbs.gcd k < b.natAbs.gcd k ∧ Prim k x (r*y) ∧ ¬(3:ℤ) ∣ y ∧
      (x*y).natAbs.gcd k = (a*b).natAbs.gcd k ∧ H a (r*b) = H x (r*y) := by
  obtain ⟨p,hp,pb,pk⟩ := Nat.Prime.not_coprime_iff_dvd.mp fail
  have div := Int.natCast_dvd.mpr pb
  have ne : p ≠ 3 := by rintro rfl;exact hb div
  have no := act.simple p hp pk ne
  obtain ⟨L,rfl⟩ := pk
  have pl : 0 < L := Nat.pos_of_mul_pos_left hk
  have pn : ¬ p ∣ L := fun h => no (Nat.mul_dvd_mul_left _ h)
  have cop := hp.coprime_iff_not_dvd.mpr pn
  obtain ⟨y,py,e⟩ := lift p L pn b div
  have hm : a ≡ a [ZMOD (↑(p*L:ℕ):ℤ)] := Int.ModEq.refl _
  have er := e.mul_left r
  rw [mul_left_comm r (p:ℤ)] at er
  have pr' := (prim_iff hm er).mp pr
  have pa : (a : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => pr' p hp (dvd_mul_right _ _) h (dvd_mul_right _ _)
  have pd : ((r*y:ℤ) : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd,Int.natAbs_mul,hp.dvd_mul]
    refine not_or.mpr ⟨?_,mt Int.natCast_dvd.mpr py⟩
    rcases hr with rfl|rfl
    · exact hp.not_dvd_one
    · exact mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ne
  obtain ⟨u,hu⟩ := ((ZMod.isUnit_iff_coprime p L).mpr cop).exists_left_inv
  obtain ⟨t,ht⟩ := ZMod.intCast_surjective (u*(a:ZMod L))
  have et : (p:ZMod L)*t = a := by rw [ht,← mul_assoc,mul_comm _ u,hu,one_mul]
  refine ⟨p*t,y,smaller hp pl py e, after hp a _ t pd et pr',?_,?_,?_⟩
  · intro hy
    exact hb ((div_iff three e).mpr (dvd_mul_of_dvd_right hy _))
  · exact (preserved cop a t y et).trans (gcd_eq (e.mul_left a)).symm
  · exact (act.eq hm er).trans (act.changePair p L rfl hp ne cop a _ t pa pd et pr')

theorem normal (hk : 0 < k) (three : 3 ∣ k) (act : Moves k H)
    (a b r : ℤ) (pr : Prim k a (r*b)) (hb : ¬ (3:ℤ) ∣ b) (hr : r = 1 ∨ r = 3) :
    ∃ t : ℤ, t.natAbs.gcd k = (a*b).natAbs.gcd k ∧ H a (r*b) = H t r := by
  by_cases h : b.natAbs.Coprime k
  · exact base hk act _ _ _ h
  obtain ⟨x,y,lt,prim,no,g,eq⟩ := decrease hk three act a b r pr hb hr h
  obtain ⟨t,ht,et⟩ := normal hk three act x y r prim no hr
  exact ⟨t,ht.trans g,eq.trans et⟩
termination_by b.natAbs.gcd k

theorem not_three (three : 3 ∣ k) {a b t : ℤ} (ha : a%3 ≠ 0) (hb : ¬ (3:ℤ) ∣ b)
    (he : t.natAbs.gcd k = (a*b).natAbs.gcd k) : t%3 ≠ 0 := by
  intro ht
  have d : 3 ∣ t.natAbs.gcd k :=
    Nat.dvd_gcd (Int.natCast_dvd.mp (Int.dvd_iff_emod_eq_zero.mpr ht)) three
  rw [he] at d
  have hd := dvd_trans d (Nat.gcd_dvd_left _ _)
  rw [Int.natAbs_mul,Nat.prime_three.dvd_mul] at hd
  exact hd.elim (fun h => ha (Int.dvd_iff_emod_eq_zero.mp (Int.natCast_dvd.mpr h)))
    (fun h => hb (Int.natCast_dvd.mpr h))

theorem compare_normal (l : Level k ps) (upper : Level (3*k) ps)
    (cover : Covers (3*k) ps) (a b : ℤ) (pr : Prim (3*k) a b)
    (ha : a%3 ≠ 0) (hb : b%3 ≠ 0) :
    ∃ t : ℤ, t%3 ≠ 0 ∧ t.natAbs.gcd (3*k) = (a*b).natAbs.gcd (3*k) ∧
      compareThree k ps a b = compareThree k ps t 1 := by
  have no : ¬(3:ℤ) ∣ b := mt Int.dvd_iff_emod_eq_zero.mp hb
  obtain ⟨t,h,e⟩ := normal upper.pos (dvd_mul_right _ _) (both l upper cover)
    a b 1 (by simpa) no (Or.inl rfl)
  rw [one_mul] at e
  exact ⟨t,not_three (dvd_mul_right _ _) ha no h,h,e⟩

theorem add_normal (up : Level (3*k) (3::ps)) (no : ¬3 ∣ k)
    (cover : Covers (3*k) (3::ps)) (a b : ℤ) (pr : Prim (3*k) a b)
    (hb : b%3 = 0) : ∃ t : ℤ, t%3 ≠ 0 ∧ addThree k ps a b = addThree k ps t 3 := by
  have div : (3:ℤ) ∣ b := Int.dvd_iff_emod_eq_zero.mpr hb
  have ha : a%3 ≠ 0 := fun h => pr 3 Nat.prime_three (dvd_mul_right _ _)
    (Int.dvd_iff_emod_eq_zero.mpr h) div
  obtain ⟨d,nd,ed⟩ := lift 3 k no b div
  have hm : a ≡ a [ZMOD (↑(3*k:ℕ):ℤ)] := Int.ModEq.refl _
  have act := moves up cover
  obtain ⟨t,h,e⟩ := normal up.pos (dvd_mul_right _ _) act a d 3 ((prim_iff hm ed).mp pr)
    nd (Or.inr rfl)
  exact ⟨t,not_three (dvd_mul_right _ _) ha nd h,(act.eq hm ed).trans e⟩

theorem paired_zero (l : Level k ps) (upper : Level (3*k) ps) (div : 3 ∣ k)
    (cover : Covers (3*k) ps)
    (constant : ∀ s t : ℤ, s%3 ≠ 0 → t%3 ≠ 0 →
      s.natAbs.gcd (3*k) = t.natAbs.gcd (3*k) →
      boundary (3*k) ps s = boundary (3*k) ps t)
    (x y : ℤ) (hx : x%3 ≠ 0) (hy : y%3 ≠ 0) : compareThree k ps x y = 0 := by
  apply VanishingBridge.paired l upper div (paired_laws l upper) _
    (compare_normal l upper cover) constant _ x y hx hy
  · intro t
    apply (both l upper cover).eq _ (Int.ModEq.refl _)
    simp [Int.ModEq]
  · rw [← compare_value l upper div 1 (by decide),compareThree,diagonal upper,diagonal l,zero_add]

theorem adjoined_zero (l : Level k ps) (up : Level (3*k) (3::ps))
    (no : ¬3 ∣ k) (cover : Covers (3*k) (3::ps))
    (zero : ∀ t : ℤ, t%3 ≠ 0 → boundary k ps t = 0)
    (x y : ℤ) : addThree k ps x y = 0 :=
  VanishingBridge.adjoined l no (laws up) (add_normal up no cover) zero x y

end FirstPrimes.NormalizePair
