import FirstPrimes.ParityObstruction

namespace FirstPrimes.NoReducedSigns
open FirstPrimes.BinaryPeriod FirstPrimes.UnitPeel FirstPrimes.PrimeInversion
open FirstPrimes.TransferBits FirstPrimes.ResidueMoves FirstPrimes.FloorBoundary
open FirstPrimes.UnitOrbit FirstPrimes.ExceptionalOrbit Finset

def support : List ℕ → Finset ℕ
  | [] => {1}
  | r::rs =>
    let s := support rs
    let t := s.image (r*·)
    (s ∪ t) \ (s ∩ t)

theorem included (rs : List ℕ) (big : ∀ r ∈ rs, 1<r) : 1 ∈ support rs := by
  induction rs with
  | nil => simp [support]
  | cons r rs ih =>
    have h : 1 ∉ (support rs).image (r*·) := by
      intro g
      obtain ⟨a,_,e⟩ := mem_image.mp g
      have := Nat.le_of_dvd (by decide : 0<1) (show r ∣ 1 from ⟨a,e.symm⟩)
      exact (big r (by simp)).not_ge this
    simp [support,h,ih (fun a ha => big a (by simp [ha]))]

theorem divides (rs : List ℕ) : ∀ a ∈ support rs, a ∣ rs.prod := by
  induction rs with
  | nil => simp [support]
  | cons r rs ih =>
    intro a ha
    rw [support] at ha
    rw [List.prod_cons]
    rcases mem_union.mp (mem_sdiff.mp ha).1 with h|h
    · exact dvd_mul_of_dvd_right (ih a h) _
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      exact mul_dvd_mul_left r (ih b hb)

theorem expansion {n : ℕ} (rs : List ℕ) (big : ∀ r ∈ rs, 1<r)
    (f : ZMod n → F) (x : ZMod n) :
    cube rs f x = ∑ i ∈ support rs, f (i*x) := by
  induction rs generalizing x with
  | nil => simp [cube,support]
  | cons r rs ih =>
    let s := support rs
    let t := s.image (r*·)
    have g := ih (fun a ha => big a (by simp [ha]))
    have b : s ∩ t ⊆ s ∪ t := fun _ ha => mem_union_left _ (mem_inter.mp ha).1
    rw [cube,g,g,support,sum_sdiff_eq_sub b,CharTwo.sub_eq_add,sum_union_inter,
      sum_image (show Set.InjOn (r*·) ↑s from fun _ _ _ _ e =>
        Nat.eq_of_mul_eq_mul_left (show 0<r from lt_trans zero_lt_one (big r (by simp))) e)]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.cast_mul,mul_left_comm,← mul_assoc]

variable {k : ℕ} {ps : List ℕ}

theorem exclude (l : Level k ps)
    (van : ∀ (n : ℕ) [NeZero n] [Nontrivial (ZMod n)], Odd n → (3*k).Coprime n →
      ∀ x : ZMod n, IsUnit x → cube (3::ps) (corr n) x = 0) : False := by
  obtain ⟨p,b,hp,op,cp,hb,iv⟩ := auxiliary (3*k) (Odd.mul (by decide) l.odd)
  letI : Fact p.Prime := ⟨hp⟩
  have big : ∀ r ∈ 3::ps, 1<r := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl|h
    · decide
    · exact (l.hp r h).1.one_lt
  have dv (a : ℕ) (ha : a ∈ support (3::ps)) : a ∣ 3*k :=
    dvd_trans (divides _ a ha) (by rw [List.prod_cons];exact mul_dvd_mul_left 3 l.dvd)
  refine ParityObstruction.obstruction op hb iv
    (fun a ha => Odd.of_dvd_nat (Odd.mul (by decide : Odd 3) l.odd) (dv a ha))
    (fun a ha => cp.symm.coprime_dvd_left (dv a ha)) ⟨1,included _ big⟩ ?_
  intro e y hy
  cases e with
  | zero =>
    apply sum_eq_zero
    intro i _
    unfold corr DoubleCorr.B
    rw [Int.cast_sum]
    apply sum_eq_zero
    intro x _
    have h : x = 0 := ZMod.val_injective _ (by have := x.val_lt;rw [ZMod.val_zero];change x.val < 1 at this;omega)
    simp [h,DoubleCorr.H]
  | succ e =>
    letI : Fact (1<p^(e+1)) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
    have t := van (p^(e+1)) op.pow (cp.symm.pow_right _)
      y ((ZMod.isUnit_iff_coprime _ _).mpr (hy.pow_right _))
    rw [expansion _ big] at t
    simpa only [Nat.cast_mul] using t

theorem adjoined {d q : ℕ} [Fact q.Prime] (l : Level k ps)
    (up : Level (3*k) (3::ps)) (no : ¬ 3 ∣ k) (full : Full k ps) (cover : Covers (3*k) (3::ps))
    (eq : k = d*q) (co : d.Coprime q) (big : 1 < d) (hq : 7 ≤ q) :
    ¬ (Invariant k ∨ Twist k d q) :=
  fun sign => exclude l fun _ _ _ => BinaryPeriod.adjoined l up no full cover eq co big hq sign

theorem paired (l : Level k ps) (up : Level (3*k) ps) (div : 3 ∣ k)
    (cover : Covers (3*k) ps) (full : Full (3*k) ps) : ¬ Invariant (3*k) :=
  fun sign => exclude l fun _ _ _ => BinaryPeriod.paired l up div cover full sign

end FirstPrimes.NoReducedSigns
