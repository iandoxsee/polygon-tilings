import FirstPrimes.KernelLifts

namespace FirstPrimes.ParityObstruction
open FirstPrimes.BinaryPeriod FirstPrimes.UnitPeel FirstPrimes.KernelLifts
open FirstPrimes.ShortShifts FirstPrimes.ParityIsolation Finset

variable {p b : ℕ} [Fact p.Prime] {ds : Finset ℕ}

def D (j : ↥ds × Bool) := if j.2 then 2*j.1.val else j.1.val

theorem inj (od : ∀ d ∈ ds, Odd d) : Function.Injective (D (ds:=ds)) := by
  rintro ⟨⟨x,hx⟩,a⟩ ⟨⟨y,hy⟩,c⟩ h
  obtain ⟨u,r⟩ := od x hx
  obtain ⟨v,s⟩ := od y hy
  cases a <;> cases c <;> simp [D] at * <;> omega

omit [Fact p.Prime] in
theorem cop (op : Odd p) (ud : ∀ d ∈ ds, d.Coprime p) (j : ↥ds × Bool) : (D j).Coprime p := by
  unfold D
  have := ud _ j.1.property
  split
  · exact (Nat.coprime_two_left.mpr op).mul_left this
  · exact this

def A (e : ℕ) (i : Fin (p/2) × ↥ds × Bool) := tau e i.1 * D i.2

theorem distinct (op : Odd p) (od : ∀ d ∈ ds, Odd d) (ud : ∀ d ∈ ds, d.Coprime p)
    (e N : ℕ) (dv : N ∣ p^(e+1)) (hn : 1 < N)
    (large : ∀ j : ↥ds × Bool, D j ^ (p-1) < N)
    (i j : Fin (p/2) × ↥ds × Bool)
    (eq : (A e i:ZMod N) = A e j ∨ (A e i:ZMod N) = -(A e j:ZMod N)) : i=j := by
  have hp := (Fact.out : p.Prime)
  have pp : p ∣ N := by
    obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp dv
    exact dvd_pow_self _ (by intro h;rw [h,pow_zero] at hn;omega)
  letI : NeZero N := ⟨by omega⟩
  have ev : Even (p-1) := by obtain ⟨w,hw⟩ := op;exact ⟨w,by omega⟩
  have val (a : Fin (p/2) × ↥ds × Bool) :
      (A e a:ZMod N)^(p-1) = ↑(D a.2^(p-1):ℕ) := by
    have r := congrArg (ZMod.castHom dv (ZMod N)) (root a.1 e)
    rw [map_pow,map_natCast,map_one] at r
    rw [A,Nat.cast_mul,mul_pow,r,one_mul,Nat.cast_pow]
  have dd : i.2=j.2 := by
    apply inj od
    apply Nat.pow_left_injective (n:=p-1) (by have := hp.two_le;omega)
    have r : (A e i:ZMod N)^(p-1)=(A e j:ZMod N)^(p-1) := by
      rcases eq with t|t <;> simp only [t,ev.neg_pow]
    rw [val,val] at r
    have v := congrArg ZMod.val r
    rw [ZMod.val_natCast_of_lt (large _),ZMod.val_natCast_of_lt (large _)] at v
    exact v
  apply Prod.ext _ dd
  apply separate (e:=e) op
  have u := (ZMod.isUnit_iff_coprime _ _).mpr (cop op ud j.2)
  simp only [A,Nat.cast_mul,dd,← neg_mul] at eq
  rcases eq with t|t <;> have r := congrArg (ZMod.castHom pp (ZMod p)) t <;>
    simp only [map_mul,map_neg,map_natCast,u.mul_left_inj] at r
  · exact Or.inl r
  · exact Or.inr r

theorem obstruction (op : Odd p) (hb : 0<b) (iv : (2:ZMod p)^b = -1)
    (od : ∀ d ∈ ds, Odd d) (ud : ∀ d ∈ ds, d.Coprime p) (ne : ds.Nonempty) :
    ¬ Law p ds := by
  intro law
  have hp := (Fact.out : p.Prime)
  let B := bound (Fin (p/2) × ↥ds × Bool)
  let M := univ.sup (fun j : ↥ds × Bool => D j ^ (p-1)) + 1
  let e := B*M
  have large : B*M < p^(e+1) :=
    lt_of_lt_of_le (show e < 2^e from Nat.lt_two_pow_self) (le_trans (Nat.pow_le_pow_left hp.two_le e)
      (Nat.pow_le_pow_right hp.pos (Nat.le_succ e)))
  have size : 1 < Fintype.card (Fin (p/2) × ↥ds × Bool) := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
      Fintype.card_coe,← mul_assoc]
    have := Nat.mul_pos (by have := hp.two_le;omega : 0 < p/2) (card_pos.mpr ne)
    omega
  refine independent (n:=p^(e+1)) (A (ds:=ds) e) size op.pow
    (lt_of_le_of_lt (Nat.le_mul_of_pos_right B (show 0<M by unfold M;omega)) large)
    (fun i => (((good i.1).pow_left _).mul_left (cop op ud i.2)).pow_right _) ?_ ?_
  · intro g N h boundg
    have gpos : 0 < g := Nat.pos_of_mul_pos_right (show 0 < g*N by rw [h];exact pow_pos hp.pos _)
    have lt : M<N := by
      apply (Nat.mul_lt_mul_left gpos).mp
      rw [h]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ boundg) large
    apply distinct op od ud e N ⟨g,by rw [mul_comm,h]⟩ (by unfold M at lt;omega)
    intro j
    exact lt_trans (Nat.lt_succ_of_le (le_sup (f:=fun j : ↥ds × Bool => D j ^ (p-1)) (mem_univ j))) lt
  · intro x
    rw [← all_residues op hb iv ud law e x.val,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_prod_type,← sum_coe_sort ds]
    apply sum_congr rfl
    intro j _
    rw [Fintype.sum_bool,bits]
    simp only [A,D,if_true,Bool.false_eq_true,if_false,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val]
    congr 2
    ring

end FirstPrimes.ParityObstruction
