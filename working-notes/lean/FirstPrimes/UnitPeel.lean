import FirstPrimes.PrimeInversion
import FirstPrimes.ShortShifts

namespace FirstPrimes.UnitPeel
open FirstPrimes.BinaryPeriod FirstPrimes.DoubleCorr FirstPrimes.ParityIsolation
open FirstPrimes.ShortShifts Finset

variable {n : ℕ} [NeZero n]

def h (x : ZMod n) : F := H x

omit [NeZero n] in
theorem bits (x : ZMod n) : h x = bit (2*x) + bit x := by
  rw [h,H,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,CharTwo.sub_eq_add];rfl

def low (n : ℕ) [NeZero n] := univ.filter (fun x : ZMod n => 2*x.val<n)
def reps (n : ℕ) [NeZero n] := univ.filter (fun x : (ZMod n)ˣ => 2*x.val.val<n)

theorem opp [Nontrivial (ZMod n)] (o : Odd n) (x : (ZMod n)ˣ) :
    -x ∈ reps n ↔ x ∉ reps n := by
  letI : NeZero x.val := ⟨x.ne_zero⟩
  simp only [reps,mem_filter,mem_univ,true_and,Units.val_neg,ZMod.val_neg_of_ne_zero]
  obtain ⟨b,hb⟩ := o
  omega

theorem sym (o : Odd n) (x : (ZMod n)ˣ) : h (-x).val = h x.val := by
  rw [h,h,Units.val_neg,negative o,Int.cast_neg,CharTwo.neg_eq]

theorem scaled {p N : ℕ} [NeZero N] (op : Odd p) (eq : p*N=n) (y : ℕ) :
    h (↑(p*y:ℕ):ZMod n) = h (y:ZMod N) := by
  rw [bits,bits,scale eq op y,show (2:ZMod n)*↑(p*y:ℕ)=↑(p*(2*y):ℕ) by push_cast;ring,
    scale eq op,Nat.cast_mul,Nat.cast_ofNat]

theorem sumlow (a : ZMod n) :
    corr n a = ∑ x ∈ low n, h x*h (a*x) := by
  simp only [low,h,corr,B,Int.cast_sum,Int.cast_mul]

theorem peel {p e : ℕ} [Fact p.Prime] (op : Odd p) (a : ℕ) :
    corr (p^(e+1)) a =
      (∑ x ∈ reps (p^(e+1)), h x.val*h ((a:ZMod (p^(e+1)))*x.val)) + corr (p^e) a := by
  have hp := (Fact.out : p.Prime)
  have val (x : ZMod (p^e)) :
      (↑(p*x.val:ℕ):ZMod (p^(e+1))).val=p*x.val :=
    ZMod.val_natCast_of_lt (by rw [pow_succ'];exact Nat.mul_lt_mul_of_pos_left x.val_lt hp.pos)
  have test (x : ZMod (p^(e+1))) : IsUnit x ↔ ¬p ∣ x.val := by
    have t := ZMod.isUnit_iff_coprime x.val (p^(e+1))
    rw [ZMod.natCast_zmod_val,Nat.coprime_pow_right_iff (by omega),Nat.coprime_comm,
      hp.coprime_iff_not_dvd] at t
    exact t
  classical
  rw [sumlow,sumlow,← sum_filter_add_sum_filter_not _ IsUnit]
  congr 1
  · symm
    refine sum_bij (fun x _ => x.val) ?_ (fun _ _ _ _ e => Units.ext e) ?_ (fun _ _ => rfl)
    · intro x hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,x.isUnit⟩
    · intro x hx
      obtain ⟨b,c⟩ := mem_filter.mp hx
      exact ⟨c.unit,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp b).2⟩,rfl⟩
  · symm
    refine sum_bij (fun x _ => (↑(p*x.val:ℕ):ZMod (p^(e+1)))) ?_ ?_ ?_ ?_
    · intro x hx
      have hx' := (mem_filter.mp hx).2
      simp only [low,mem_filter,mem_univ,true_and,test,not_not,val]
      exact ⟨by rw [mul_left_comm,pow_succ'];exact Nat.mul_lt_mul_of_pos_left hx' hp.pos,
        dvd_mul_right _ _⟩
    · intro x _ y _ e
      have t := congrArg ZMod.val e
      rw [val,val] at t
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hp.pos t)
    · intro y hy
      obtain ⟨u,z⟩ := mem_filter.mp hy
      rw [test,not_not] at z
      obtain ⟨v,hv⟩ := z
      have r := (mem_filter.mp u).2
      rw [hv,mul_left_comm,pow_succ',Nat.mul_lt_mul_left hp.pos] at r
      have h1 := ZMod.val_natCast_of_lt (show v < p^e by omega)
      refine ⟨v,mem_filter.mpr ⟨mem_univ _,by rw [h1];exact r⟩,?_⟩
      dsimp only
      rw [h1,← hv,ZMod.natCast_zmod_val]
    · intro x _
      have eq := (pow_succ' p e).symm
      dsimp only
      rw [← Nat.cast_mul,mul_left_comm a p,scaled op eq,scaled op eq,Nat.cast_mul,ZMod.natCast_zmod_val]

open FirstPrimes.FiberCorrelation FirstPrimes.PrimeInversion
variable {p b : ℕ} [Fact p.Prime] {ds : Finset ℕ}

def Law (p : ℕ) [Fact p.Prime] (ds : Finset ℕ) :=
  ∀ e : ℕ, ∀ y : ℕ, y.Coprime p → ∑ i ∈ ds, corr (p^e) (↑(i*y:ℕ)) = 0

def ker (p e : ℕ) [Fact p.Prime] :=
  (reps (p^(e+1))).filter (fun x => x^(p-1) = 1)

theorem linear (op : Odd p) (hb : 0 < b) (iv : (2:ZMod p)^b = -1)
    (ud : ∀ i ∈ ds, i.Coprime p) (law : Law p ds) (e : ℕ) (y : ℕ) (hy : y.Coprime p) :
    ∑ t ∈ ker p e, ∑ i ∈ ds, h ((i:ZMod (p^(e+1)))*((y:ZMod (p^(e+1)))*t.val)) = 0 := by
  have hp : p.Prime := Fact.out
  letI : Fact (1<p^(e+1)) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
  let f (x : (ZMod (p^(e+1)))ˣ) := h x.val
  have us (i : ↥ds) : IsUnit (i.val:ZMod (p^(e+1))) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((ud _ i.property).pow_right _)
  let a (i : ↥ds) : (ZMod (p^(e+1)))ˣ := (us i).unit
  have eq (z : (ZMod (p^(e+1)))ˣ) : ∑ i : ↥ds, ∑ x ∈ reps (p^(e+1)), f x * f (a i*z*x) = 0 := by
    have u := z.isUnit
    have uz := ZMod.isUnit_iff_coprime z.val.val (p^(e+1))
    rw [ZMod.natCast_zmod_val,Nat.coprime_pow_right_iff (by omega)] at uz
    have g := law (e+1) _ (uz.mp u)
    simp_rw [peel (e:=e) op] at g
    rw [sum_add_distrib,law e _ (uz.mp u),add_zero] at g
    simp only [Nat.cast_mul,ZMod.natCast_zmod_val] at g
    rw [← sum_coe_sort ds] at g
    simpa only [f,a,Units.val_mul,IsUnit.unit_spec] using g
  have ev : Even (p-1) := by obtain ⟨w,hw⟩ := op;exact ⟨w,by omega⟩
  have sn (x : (ZMod (p^(e+1)))ˣ) : f (-x) = f x := sym op.pow _
  have van := vanish (reps (p^(e+1))) (p-1) (b*p^e) (mul_pos hb (pow_pos hp.pos _))
    (invert hp op iv e) univ a f (stable (opp op.pow) ev f sn) eq
  have sg (x : (ZMod (p^(e+1)))ˣ) : ∑ i : ↥ds, f (a i * -x) = ∑ i : ↥ds, f (a i*x) := by
    simp_rw [mul_neg,sn]
  have uy := (ZMod.isUnit_iff_coprime y (p^(e+1))).mpr (hy.pow_right _)
  have r := fibers (opp op.pow) ev _ sg van uy.unit
  simp_rw [← sum_coe_sort ds]
  simpa only [ker,f,a,Units.val_mul,IsUnit.unit_spec] using r

end FirstPrimes.UnitPeel
