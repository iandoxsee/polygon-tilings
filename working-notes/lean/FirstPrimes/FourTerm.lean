import FirstPrimes.SquareCorrection

namespace FirstPrimes.FourTerm
open FirstPrimes.Centered FirstPrimes.SquareCorrection FirstPrimes.LeafParity
open FirstPrimes.TransferBits FirstPrimes.TripleLift FirstPrimes.MobiusParity
open FirstPrimes.VanishingBridge FirstPrimes.AuxiliaryThree FirstPrimes.Adjacent
open FirstPrimes.DirectMove Finset

variable {k : ℕ} {ps : List ℕ} {c d : ℤ}

theorem prim_swap : Prim k c d ↔ Prim k d c :=
  ⟨fun h p hp div a b => h p hp div b a, fun h p hp div a b => h p hp div b a⟩

theorem prim_left : Prim k (c-d) d ↔ Prim k c d := by
  constructor
  · exact fun h p hp div a b => h p hp div (dvd_sub a b) b
  · exact fun h p hp div a b => h p hp div (by simpa using dvd_add a b) b

theorem prim_right : Prim k (c-d) c ↔ Prim k c d := by
  constructor
  · exact fun h p hp div a b => h p hp div (dvd_sub a b) a
  · exact fun h p hp div a b => h p hp div b (by simpa using dvd_sub b a)

private theorem combine {xs : List ℤ} {x : ℤ} {a b c d e f g : ℤ → ℤ} {m : ℤ}
    (h : OnCube (fun z => 24*(a z+b z+c z-d z) = m*(2*e z-f z-g z)) xs x) :
    24*(alt xs a x + alt xs b x + alt xs c x - alt xs d x) =
      m*(2*alt xs e x-alt xs f x-alt xs g x) := by
  induction xs generalizing x with
  | nil => exact h
  | cons p xs ih =>
    obtain ⟨h0,h1⟩ := h
    simp only [alt]
    linear_combination ih h0 - ih h1

def tot (k : ℕ) (ps : List ℕ) (a b : ℤ) := alt (primes ps) (dataAt k a b) 1

theorem signed (l : Level k ps) (pr : Prim k c d) :
    8 ∣ tot k ps c d + tot k ps d c + tot k ps (c-d) d - tot k ps (c-d) c := by
  let G' (x : ℤ) := alt (primes ps) (entry k x.natAbs) 1
  have he : 24*(tot k ps c d + tot k ps d c + tot k ps (c-d) d - tot k ps (c-d) c) =
      (k:ℤ)*(2*G' (c-d)-G' c-G' d) := by
    unfold tot G'
    apply combine
    apply support l.pos (by simpa using l.dvd') (by decide) l.pos'
    intro z v hv eq
    have vd : v ∣ k := Int.natCast_dvd_natCast.mp (eq ▸ dvd_mul_left _ _)
    have e {a b : ℤ} (h : Prim k a b) :
        (dataAt k a b z : ℚ) = k * delta v a b := values l.pos (leaf l.odd h) _ _ hv eq
    letI : NeZero v := ⟨hv.ne'⟩
    rw [entry_eq _ v l.pos z eq,entry_eq _ v l.pos z eq,entry_eq _ v l.pos z eq]
    apply Int.cast_injective (α := ℚ)
    unfold G
    push_cast
    rw [e pr, e (prim_swap.mp pr),e (prim_left.mpr pr),e (prim_right.mpr pr)]
    linear_combination (k:ℚ)*exact_four v (Odd.of_dvd_nat l.odd vd) c d
  have hm : 64 ∣ (k:ℤ)*(2*G' (c-d)-G' c-G' d) :=
    dvd_mul_of_dvd_right (dvd_sub (dvd_sub (dvd_mul_of_dvd_right (SquareCorrection.correction l _) _)
      (SquareCorrection.correction l _)) (SquareCorrection.correction l _)) _
  omega

theorem four (l : Level k ps) (c d : ℤ) : Four (extendJ k ps) c d := by
  unfold Four extendJ
  rw [prim_swap (c:=d) (d:=c),prim_left,prim_right]
  by_cases h : Prim k c d
  · simp only [if_pos h]
    have hv {a b : ℤ} (p : Prim k a b) : 2 ∣ tot k ps a b := (TransferBits.integral l (leaf l.odd p)).1
    have h1 := hv h
    have h2 := hv (prim_swap.mp h)
    have h3 := hv (prim_left.mpr h)
    have h4 := hv (prim_right.mpr h)
    have hs := signed l h
    unfold j bit
    rw [← Int.cast_add,← Int.cast_add,← Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
    unfold tot at *
    omega
  · simp [h]

theorem congr_delta (l : Level k ps) (a b c d : ℤ) (pr : Prim k a b ↔ Prim k c d)
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    (h : ∀ v : ℕ, 0 < v → v ∣ k → delta v a b = s * delta v c d) :
    extendJ k ps a b = extendJ k ps c d := by
  by_cases hp : Prim k a b
  · have hq := pr.mp hp
    have hw : tot k ps a b = s * tot k ps c d := by
      unfold tot
      apply linear (d:=1) _ (by decide)
      apply support l.pos (by simpa using l.dvd') (by decide) l.pos'
      intro z v hv eq
      have vd : v ∣ k := Int.natCast_dvd_natCast.mp (eq ▸ dvd_mul_left _ _)
      rw [one_mul]
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_mul, values l.pos (leaf l.odd hp) _ _ hv eq,
        values l.pos (leaf l.odd hq) _ _ hv eq]
      change (k:ℚ) * delta v a b = s*((k:ℚ)*delta v c d)
      rw [h v hv vd,mul_left_comm]
    have ev : 2 ∣ tot k ps c d := (TransferBits.integral l (leaf l.odd hq)).1
    simp only [extendJ,if_pos hp,if_pos hq,j]
    apply MobiusParity.read
    unfold tot at *
    rcases hs with rfl|rfl <;> omega
  · simp [extendJ,hp,mt pr.mpr hp]

theorem negD (v : ℕ) [NeZero v] (c d : ℤ) : D v (-c) d = - D v c d := by
  rw [zm,zm,Int.cast_neg]
  change (v:ℚ)*(∑ i : ZMod v, a (-(c:ZMod v)*i) * a ((d:ZMod v)*i)) =
    -((v:ℚ)*∑ i : ZMod v, a ((c:ZMod v)*i) * a ((d:ZMod v)*i))
  simp only [neg_mul,LeafParity.neg,sum_neg_distrib,mul_neg]

theorem laws (l : Level k ps) : Laws (extendJ k ps) := by
  refine ⟨?_,?_,four l⟩
  · intro a b
    apply congr_delta l _ _ _ _ (by simp only [Prim,dvd_neg]) (-1) (Or.inr rfl)
    intro v hv _
    letI : NeZero v := ⟨hv.ne'⟩
    rw [delta,delta,negD,negD]
    ring
  · intro a b
    have hp : Prim k a b ↔ Prim k (2*b) a := by
      constructor
      · intro h p pp pk pd pa
        have ne : ¬ p ∣ 2 := by
          rw [Nat.prime_dvd_prime_iff_eq pp Nat.prime_two]
          intro e
          rw [e] at pk
          obtain ⟨m,hm⟩ := l.odd
          omega
        rw [Int.natCast_dvd,Int.natAbs_mul,show (2:ℤ).natAbs = 2 by decide] at pd
        exact h p pp pk pa (Int.natCast_dvd.mpr ((pp.dvd_mul.mp pd).resolve_left ne))
      · exact fun h p pp pk pa pb => h p pp pk (dvd_mul_of_dvd_right pb _) pa
    apply congr_delta l _ _ _ _ hp (-1) (Or.inr rfl)
    intro v hv vd
    letI : NeZero v := ⟨hv.ne'⟩
    have co : Nat.Coprime 2 v := Nat.prime_two.coprime_iff_not_dvd.mpr
      (by obtain ⟨m,hm⟩ := Odd.of_dvd_nat l.odd vd;omega)
    rw [delta,delta,show D v (2*b) (2*a) = D v b a from scale 2 v co b a,
      DirectMove.symmetry v b a,DirectMove.symmetry v (2*b) a]
    push_cast
    ring

theorem zero_left (_l : Level k ps) (x : ℤ) : extendJ k ps 0 x = 0 := by
  have e (v : ℕ) (c : ℤ) : D v 0 c = 0 := by simp [D,SawMove.A]
  have clear (s : List ℤ) (z : ℤ) : alt s (dataAt k 0 x) z = 0 := by
    induction s generalizing z with
    | nil => simp [alt,dataAt,scaled,e]
    | cons p s ih => simp only [alt,ih,sub_self]
  simp [extendJ,j,bit,clear]

theorem diagonal (l : Level k ps) (x : ℤ) : extendJ k ps x x = 0 := by
  have h := four l x 0
  unfold Four at h
  rw [sub_zero,zero_left l] at h
  exact (show ∀ a b : Bit, a+0+a+b=0 → b=0 by decide) _ _ h

theorem paired_laws (l : Level k ps) (up : Level (3*k) ps) :
    Laws (compareThree k ps) := by
  have a := laws up
  have b := laws l
  refine ⟨fun x y => by rw [compareThree,a.neg,b.neg]; rfl,
    fun x y => by rw [compareThree,a.swap x y,b.swap x y];rfl,?_⟩
  intro x y
  have h := a.four x y
  have g := b.four x y
  unfold Four at *
  unfold compareThree
  rw [← show extendJ (3*k) ps x y + extendJ (3*k) ps y x + extendJ (3*k) ps (x-y) y +
      extendJ (3*k) ps (x-y) x + (extendJ k ps x y + extendJ k ps y x + extendJ k ps (x-y) y +
      extendJ k ps (x-y) x) = 0 by rw [h,g,add_zero]]
  abel

end FirstPrimes.FourTerm
