import FirstPrimes.QuarterFloor

/-! Nonvanishing at a single odd level, without a factor of three. -/
namespace FirstPrimes.QuarterPeriod
open FirstPrimes.TransferBits FirstPrimes.Adjacent FirstPrimes.VanishingBridge
open FirstPrimes.PathEight FirstPrimes.PathCancel FirstPrimes.ColumnPath
open FirstPrimes.BuildPath FirstPrimes.PeriodBridge FirstPrimes.IntegerPeriod
open FirstPrimes.BinaryPeriod FirstPrimes.UnitPeel FirstPrimes.PrimeInversion
open FirstPrimes.NoReducedSigns FirstPrimes.PeriodDifference Finset
variable {n k : ℕ} {ps : List ℕ}

theorem edges (l : Level k ps) (zz : ∀ x y, extendJ k ps x y = 0)
    (f : Bool) (a : ℤ) (bs : List ℤ) (ok : Valid k a bs) :
    ∃ w : ℤ, (k:ℚ)*diff k ps f a bs = 4*(w:ℚ) := by
  have zero : extendJ k ps = fun _ _ => 0 :=
    funext (fun x => funext (zz x))
  obtain ⟨n,h,e⟩ := PathEight.sum l f a bs ok
  have z : path (fun _ _ => (0:Bit)) f a bs = 0 := by
    clear ok e h
    induction bs generalizing f a with
    | nil => rfl
    | cons b bs ih => simp [path,ih,edge]
  rw [zero,z,eq_comm,ZMod.intCast_zmod_eq_zero_iff_dvd] at e
  obtain ⟨w,hw⟩ := e
  exact ⟨w,by rw [h,hw];norm_num;ring⟩


theorem point (l : Level k ps) (z : ∀ x y, extendJ k ps x y = 0)
    {a : Col} (ha : 0 < a.2) (odd : Odd a.1) (cop : a.1.natAbs.Coprime a.2.toNat)
    (dv : (k:ℤ) ∣ a.2) : ∃ z : ℤ, period k ps a = 16*(z:ℚ) := by
  apply conclude l.odd (period_int l ha odd cop dv)
  obtain ⟨s,r⟩ := exists_chain a ha cop dv
  obtain ⟨h,g⟩ := SignPeriod.both dv s r
  obtain ⟨x,hx⟩ := nine l h g
  have a' : ∃ w : ℤ, (k:ℚ)*changeY k ps (s ++ [a]) = 4*(w:ℚ) := by
    unfold changeY
    rw [← ColumnPath.difference _ _ r]
    exact edges l z _ _ _ (valid _ _ (by decide) r)
  obtain ⟨w,hw⟩ := a'
  refine ⟨4*(k:ℤ)*x-3*w,?_⟩
  push_cast at *
  linear_combination (k:ℚ)*hx - 12*hw

theorem van [NeZero n] [Nontrivial (ZMod n)] (l : Level k ps)
    (z : ∀ x y, extendJ k ps x y = 0)
    (o : Odd n) (hn : k.Coprime n) (x : ZMod n) (hx : IsUnit x) :
    cube ps (corr n) x = 0 := by
  obtain ⟨u,hu,h,rfl⟩ := represent o x hx
  have hc := mul_pos l.pos hu
  have cp := hn.mul_left h
  have e (c : ℕ) (p : 0 < c) (r : c.Coprime n) (dv : k ∣ c) :
      ∃ z : ℤ, period k ps (n,c) = 16*(z:ℚ) := by
    apply point l z
    · dsimp only;exact_mod_cast p
    · dsimp only;exact_mod_cast o
    · simpa using r.symm
    · dsimp only;exact_mod_cast dv
  rw [← castE l]
  have dv := dvd_mul_right k u
  exact parity (e _ hc cp dv)
    (e _ (by positivity) ((copTwo o).mul_left cp) (dvd_mul_of_dvd_right dv 2))
    (PeriodDifference.difference l o hc cp dv)


theorem impossible (l : Level k ps)
    (z : ∀ x y : ℤ, extendJ k ps x y = 0) : False := by
  obtain ⟨p,b,hp,op,cp,hb,iv⟩ := auxiliary (3*k) (Odd.mul (by decide) l.odd)
  letI : Fact p.Prime := ⟨hp⟩
  have big : ∀ r ∈ ps, 1<r := by
    intro r hr
    exact (l.hp r hr).1.one_lt
  have dv (a : ℕ) (ha : a ∈ support (ps)) : a ∣ 3*k :=
    dvd_trans (divides _ a ha) (dvd_trans l.dvd (dvd_mul_left k 3))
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
    have t := van (n:=p^(e+1)) l z op.pow ((Nat.coprime_mul_iff_right.mp cp).2.symm.pow_right _)
      y ((ZMod.isUnit_iff_coprime _ _).mpr (hy.pow_right _))
    rw [expansion _ big] at t
    simpa only [Nat.cast_mul] using t


end FirstPrimes.QuarterPeriod
