import FirstPrimes.FourTerm
namespace FirstPrimes.ResidueMoves
open FirstPrimes.LeafParity FirstPrimes.TransferBits FirstPrimes.MobiusParity
open FirstPrimes.DirectMove FirstPrimes.FourTerm FirstPrimes.Centered
open FirstPrimes.VanishingBridge FirstPrimes.Adjacent

variable {k : ℕ} {ps qs : List ℕ} {a b c d : ℤ}

theorem reorder {l m : List ℤ} (h : l.Perm m) (f : ℤ → ℤ) (x : ℤ) :
    alt l f x = alt m f x := by
  induction h generalizing x with
  | nil => rfl
  | cons p _ ih => simp only [alt,ih]
  | swap p q s =>
    simp only [alt]
    rw [mul_left_comm p q]
    abel
  | trans _ _ h1 h2 => exact (h1 x).trans (h2 x)

theorem perm_level (l : Level k ps) (h : ps.Perm qs) : Level k qs :=
  ⟨l.pos,l.odd,h.prod_eq ▸ l.dvd,fun p hp => l.hp p (h.mem_iff.mpr hp),
    h.nodup_iff.mp l.nd,h.length_eq ▸ l.len⟩

theorem perm_bit (k : ℕ) (h : ps.Perm qs) (a b : ℤ) :
    j k ps a b = j k qs a b := by
  unfold j bit primes
  rw [reorder (h.map Nat.cast)]

theorem div_iff {m : ℕ} (d : m ∣ k) (eq : a ≡ b [ZMOD (k:ℤ)]) :
    (m:ℤ) ∣ a ↔ (m:ℤ) ∣ b := by
  have e := eq.of_dvd (Int.natCast_dvd_natCast.mpr d)
  simp only [Int.dvd_iff_emod_eq_zero]
  exact Iff.of_eq (congrArg (· = 0) e)

theorem gcd_eq (eq : a ≡ b [ZMOD (k:ℤ)]) : a.natAbs.gcd k = b.natAbs.gcd k := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    rw [← Int.natCast_dvd,← div_iff (Nat.gcd_dvd_right _ _) eq, Int.natCast_dvd]
    exact Nat.gcd_dvd_left _ _
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    rw [← Int.natCast_dvd, div_iff (Nat.gcd_dvd_right _ _) eq, Int.natCast_dvd]
    exact Nat.gcd_dvd_left _ _

theorem prim_iff (ea : a ≡ c [ZMOD (k:ℤ)]) (eb : b ≡ d [ZMOD (k:ℤ)]) :
    Prim k a b ↔ Prim k c d :=
  ⟨fun h p hp hd pa pb => h p hp hd ((div_iff hd ea).mpr pa) ((div_iff hd eb).mpr pb),
   fun h p hp hd pa pb => h p hp hd ((div_iff hd ea).mp pa) ((div_iff hd eb).mp pb)⟩

theorem respect (l : Level k ps) (ea : a ≡ c [ZMOD (k:ℤ)]) (eb : b ≡ d [ZMOD (k:ℤ)]) :
    extendJ k ps a b = extendJ k ps c d := by
  apply congr_delta l _ _ _ _ (prim_iff ea eb) 1 (Or.inl rfl)
  intro v hv vd
  letI : NeZero v := ⟨hv.ne'⟩
  have xa := (ZMod.intCast_eq_intCast_iff a c v).mpr (ea.of_dvd (Int.natCast_dvd_natCast.mpr vd))
  have xb := (ZMod.intCast_eq_intCast_iff b d v).mpr (eb.of_dvd (Int.natCast_dvd_natCast.mpr vd))
  simp only [delta,zm,Int.cast_mul,xa,xb,Int.cast_one,one_mul]

theorem scaling (l : Level k ps) {u : ℕ} (cop : u.Coprime k) (a b : ℤ) :
    extendJ k ps (u*a) (u*b) = extendJ k ps a b := by
  have pr : Prim k (u*a) (u*b) ↔ Prim k a b := by
    constructor
    · exact fun h p hp pk ha hb => h p hp pk (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)
    intro h p hp pk x y
    have no : ¬ p ∣ u := hp.coprime_iff_not_dvd.mp (cop.symm.of_dvd_left pk)
    simp only [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast,hp.dvd_mul,no,false_or] at x y
    exact h p hp pk (Int.natCast_dvd.mpr x) (Int.natCast_dvd.mpr y)
  apply congr_delta l _ _ _ _ pr 1 (Or.inl rfl)
  intro v hv vd
  letI : NeZero v := ⟨hv.ne'⟩
  rw [delta,delta,show 2*(u*b) = (u:ℤ)*(2*b) by ring,scale u v (cop.of_dvd_right vd),
    scale u v (cop.of_dvd_right vd),Int.cast_one,one_mul]

theorem after {p L : ℕ} (hp : p.Prime) (c d t : ℤ)
    (hd : (d : ZMod p) ≠ 0) (ht : (p : ZMod L)*t = c)
    (pr : Prim (p*L) c (p*d)) : Prim (p*L) (p*t) d := by
  intro q hq dq h1 h2
  have ne : q ≠ p := by
    rintro rfl
    exact hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2)
  have qL := (hq.dvd_mul.mp dq).resolve_left (mt (Nat.prime_dvd_prime_iff_eq hq hp).mp ne)
  have dv : (L:ℤ) ∣ c - (p:ℤ)*t := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub,Int.cast_mul,Int.cast_natCast,ht]
  apply pr q hq dq _ (dvd_mul_of_dvd_right h2 _)
  simpa using dvd_add (dvd_trans (Int.natCast_dvd_natCast.mpr qL) dv) h1

theorem step {p L : ℕ} (l : Level (p*L) ps) (mem : p ∈ ps) (hp : p.Prime)
    (cop : p.Coprime L) (c d t : ℤ) (hc : (c : ZMod p) ≠ 0) (hd : (d : ZMod p) ≠ 0)
    (ht : (p : ZMod L)*t = c) (pr : Prim (p*L) c (p*d)) :
    extendJ (p*L) ps c (p*d) = extendJ (p*L) ps (p*t) d := by
  letI : Fact p.Prime := ⟨hp⟩
  have pe := List.perm_cons_erase mem
  unfold extendJ
  rw [if_pos pr,if_pos (after hp c d t hd ht pr),perm_bit _ pe,perm_bit _ pe]
  exact LeafParity.move p L cop c d t hc hd ht (perm_level l pe) pr

def Covers (k : ℕ) (ps : List ℕ) :=
  ∀ p : ℕ, p.Prime → p ∣ k → p ≠ 3 → p ∈ ps ∧ ¬ p*p ∣ k

structure Moves (k : ℕ) (H : ℤ → ℤ → Bit) : Prop where
  eq : ∀ {a b c d : ℤ}, a ≡ c [ZMOD (k:ℤ)] → b ≡ d [ZMOD (k:ℤ)] → H a b = H c d
  scale : ∀ {u : ℕ}, u.Coprime k → ∀ a b : ℤ, H (u*a) (u*b) = H a b
  simple : ∀ p : ℕ, p.Prime → p ∣ k → p ≠ 3 → ¬ p*p ∣ k
  changePair : ∀ (p L : ℕ), k = p*L → p.Prime → p ≠ 3 → p.Coprime L →
    ∀ c d t : ℤ, (c : ZMod p) ≠ 0 → (d : ZMod p) ≠ 0 → (p : ZMod L)*t = c →
      Prim k c (p*d) → H c (p*d) = H (p*t) d

theorem moves (l : Level k ps) (all : Covers k ps) : Moves k (extendJ k ps) := by
  refine ⟨respect l,scaling l,fun p hp pk ne => (all p hp pk ne).2,?_⟩
  intro p L e hp ne cop c d t hc hd ht pr
  subst k
  exact step l (all p hp (dvd_mul_right _ _) ne).1 hp cop c d t hc hd ht pr

theorem both (l : Level k ps) (up : Level (3*k) ps) (all : Covers (3*k) ps) :
    Moves (3*k) (compareThree k ps) := by
  have sub : k ∣ 3*k := dvd_mul_left _ _
  have h := moves up all
  refine ⟨?_,?_,h.simple,?_⟩
  · intro a b c d ea eb
    unfold compareThree
    rw [h.eq ea eb,respect l (ea.of_dvd (Int.natCast_dvd_natCast.mpr sub))
      (eb.of_dvd (Int.natCast_dvd_natCast.mpr sub))]
  · intro u co a b
    unfold compareThree
    rw [h.scale co,scaling l (co.of_dvd_right sub)]
  intro p L e hp ne co c d t hc hd ht pr
  unfold compareThree
  rw [h.changePair p L e hp ne co c d t hc hd ht pr]
  congr 1
  have pk : p ∣ k := (hp.dvd_mul.mp (e ▸ dvd_mul_right p L : p ∣ 3*k)).resolve_left
    (mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ne)
  have mem := (all p hp (dvd_trans pk sub) ne).1
  have low : Prim k c (p*d) := fun q hq qk => pr q hq (dvd_trans qk sub)
  obtain ⟨M,rfl⟩ := pk
  have el : L = 3*M := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← e,mul_left_comm])
  have dv : M ∣ L := el.symm ▸ dvd_mul_left _ _
  have ht' : (p : ZMod M)*t = c := by
    rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_eq_intCast_iff]
    apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr dv)
    rwa [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast]
  exact step l mem hp (co.of_dvd_right dv) c d t hc hd ht' low

end FirstPrimes.ResidueMoves
