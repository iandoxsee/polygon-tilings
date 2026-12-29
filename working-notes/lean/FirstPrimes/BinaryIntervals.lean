import FirstPrimes.QuarterTwoThree

/-! Binary differences, arbitrary masks and cancellation.
A function can be vector-valued to handle every multiplier simultaneously. -/
namespace FirstPrimes.BinaryIntervals

section Algebra
variable {G V : Type*} [CommMonoid G] [AddCommGroup V] [Module (ZMod 2) V]

def delta (t : G) (f : G → V) (x : G) : V := f (t*x) + f x

def Periodic (t : G) (f : G → V) : Prop := ∀ x, f (t*x) = f x

def joint (ts : List G) (f : G → V) : G → V :=
  ts.foldr delta f

variable {t v w : G} {f : G → V}

theorem twice (x : V) : x+x=0 := by
  rw [← two_smul (ZMod 2),show (2:ZMod 2)=0 by decide,zero_smul]

theorem zero_iff : delta t f = 0 ↔ Periodic t f := by
  constructor
  · intro h x
    have a : f (t*x) + f x = 0 := congrFun h x
    exact add_right_cancel (a.trans (twice (f x)).symm)
  · intro h
    funext x
    exact (congrArg (· + f x) (h x)).trans (twice _)

omit [Module (ZMod 2) V] in
theorem commute (t v : G) (f : G → V) :
    delta t (delta v f) = delta v (delta t f) := by
  funext x
  simp only [delta,mul_left_comm v t]
  rw [add_assoc,add_assoc,add_left_comm (f (t*x)) (f (v*x))]

omit [Module (ZMod 2) V] in
theorem through (v : G) (ts : List G) (f : G → V) :
    delta v (joint ts f) = joint ts (delta v f) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change delta v (delta t (joint ts f)) = delta t (joint ts (delta v f))
    rw [commute,ih]

theorem square (t : G) (f : G → V) :
    delta t (delta t f) = delta (t^2) f := by
  funext x
  simp only [delta,pow_two,mul_assoc]
  rw [← add_assoc,add_assoc _ (f (t*x)) (f (t*x)),twice,add_zero]

theorem frobenius (t : G) (f : G → V) (j : ℕ) :
    (delta t)^[2^j] f = delta (t^(2^j)) f := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_mul, mul_two, Function.iterate_add_apply,ih,ih,square]

omit [AddCommGroup V] [Module (ZMod 2) V] in
theorem scale (h : Periodic t f) (n : ℕ) : Periodic (t^n) f := by
  intro x
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,h _,ih]

omit [Module (ZMod 2) V] in
theorem kill_later {s n : ℕ} (h : (delta t)^[s] f = 0) (le : s ≤ n) :
    (delta t)^[n] f = 0 := by
  induction n,le using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    rw [Function.iterate_succ_apply',ih]
    funext x
    simp [delta]

theorem nilpotent_iff :
    (∃ s : ℕ, 0 < s ∧ (delta t)^[s] f = 0) ↔
    ∃ j : ℕ, Periodic (t^(2^j)) f := by
  constructor
  · rintro ⟨s,_,h⟩
    refine ⟨s,zero_iff.mp ?_⟩
    rw [← frobenius]
    exact kill_later h (Nat.lt_two_pow_self).le
  · rintro ⟨j,h⟩
    exact ⟨2^j,by positivity,by rw [frobenius,zero_iff];exact h⟩

omit [AddCommGroup V] [Module (ZMod 2) V] in
theorem least_dvd {a n : ℕ} (ha : 0 < a) (h : Periodic (t^a) f)
    (least : ∀ b : ℕ, 0 < b → Periodic (t^b) f → a ≤ b)
    (hn : Periodic (t^n) f) : a ∣ n := by
  by_contra hna
  have per : Periodic (t^(n%a)) f := by
    intro x
    calc
      f (t^(n%a)*x) = f ((t^a)^(n/a)*(t^(n%a)*x)) := (scale h _ _).symm
      _ = f (t^n*x) := by rw [← mul_assoc,mul_comm _ (t^(n%a)),← pow_mul,← pow_add,Nat.mod_add_div]
      _ = f x := hn x
  exact (Nat.mod_lt n ha).not_ge (least _ (Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hna)) per)

theorem order_test {a : ℕ} (ha : 0 < a) (h : Periodic (t^a) f)
    (least : ∀ b : ℕ, 0 < b → Periodic (t^b) f → a ≤ b) :
    (∃ s : ℕ, 0 < s ∧ (delta t)^[s] f = 0) ↔ ∃ j : ℕ, a = 2^j := by
  rw [nilpotent_iff]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (least_dvd ha h least hj)
    exact ⟨k,e⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j,h⟩

theorem odd_survives {n : ℕ} (hn : Odd n) (hp : Periodic (t^n) f)
    (nt : ¬ Periodic t f) {s : ℕ} (hs : 0 < s) : (delta t)^[s] f ≠ 0 := by
  classical
  intro e
  have ex : ∃ a : ℕ, 0 < a ∧ Periodic (t^a) f := ⟨n,hn.pos,hp⟩
  let a := Nat.find ex
  have ha : 0 < a ∧ Periodic (t^a) f := Nat.find_spec ex
  have least : ∀ b : ℕ, 0 < b → Periodic (t^b) f → a ≤ b :=
    fun b hb hh => Nat.find_min' ex ⟨hb,hh⟩
  obtain ⟨j,eq⟩ := (order_test ha.1 ha.2 least).mp ⟨s,hs,e⟩
  have div := least_dvd ha.1 ha.2 least hp
  have co := ((Nat.coprime_two_right.mpr hn).pow_right j).symm
  rw [←eq] at co
  have one := Nat.eq_one_of_dvd_one (show a ∣ 1 from by
    rw [← co.gcd_eq_one];exact Nat.dvd_gcd (dvd_refl a) div)
  exact nt (by simpa only [one,pow_one] using ha.2)

omit [Module (ZMod 2) V] in
theorem same_action (eq : ∀ x, f (v*x) = f (w*x)) (ts : List G) :
    ∀ x, joint ts f (v*x) = joint ts f (w*x) := by
  induction ts with
  | nil => exact eq
  | cons t ts ih =>
    intro x
    change delta t (joint ts f) (v*x) = delta t (joint ts f) (w*x)
    simp only [delta,mul_left_comm t v,mul_left_comm t w,ih]

theorem joint_implies (ts : List G) (common : ∀ t ∈ ts, ∃ n : ℕ, ∀ x, f (v*x) = f (t^n*x))
    (h : joint ts f = 0) : (delta v)^[ts.length] f = 0 := by
  induction ts generalizing f with
  | nil => exact h
  | cons t ts ih =>
    obtain ⟨n,eq⟩ := common t List.mem_cons_self
    have hp : Periodic t (joint ts f) := zero_iff.mp h
    have hv : Periodic v (joint ts f) := fun x =>
      (same_action eq ts x).trans (scale hp n x)
    rw [List.length_cons,Function.iterate_succ_apply]
    refine ih ?_ (by rw [← through,zero_iff];exact hv)
    intro u hu
    obtain ⟨m,em⟩ := common u (List.mem_cons_of_mem t hu)
    exact ⟨m,same_action em [v]⟩

theorem joint_survives {n : ℕ} (hn : Odd n) (hp : Periodic (v^n) f)
    (nt : ¬ Periodic v f) (ts : List G)
    (common : ∀ t ∈ ts, ∃ n : ℕ, ∀ x, f (v*x) = f (t^n*x)) : joint ts f ≠ 0 := by
  intro h
  have a := joint_implies ts common h
  exact odd_survives hn hp nt (Nat.succ_pos ts.length) (kill_later a (Nat.le_succ _))

end Algebra


section Masks
open FirstPrimes.ResidueMoves FirstPrimes.QuarterObstruction
open FirstPrimes.QuarterLaw FirstPrimes.LatticeBridge Finset
variable {k : ℕ} {x y : ℤ}

abbrev Multiplier (k : ℕ) := {u : ℤ // Odd u ∧ u.natAbs.Coprime k}

def floors (M : Finset ℕ) (k : ℕ) (x : ℤ) : ZMod 2 :=
  ∑ j ∈ M, DropThree.term k x j

def residues (M : Finset ℕ) (k : ℕ) (x : ℤ) : ZMod 2 :=
  ∑ j ∈ M, ((x * ↑j % (k:ℤ) : ℤ) : ZMod 2)

def changes (M : Finset ℕ) (k : ℕ) (x : ℤ) (u : Multiplier k) : ZMod 2 :=
  floors M k (u.val*x) + floors M k x

theorem cast_odd {u : ℤ} (o : Odd u) : (u:ZMod 2) = 1 := by
  obtain ⟨n,rfl⟩ := o
  simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,
    show (2:ZMod 2)=0 by decide,zero_mul,zero_add]

theorem parity (o : Odd k) (x : ℤ) :
    ((x/(k:ℤ) : ℤ) : ZMod 2) = x + ((x%(k:ℤ) : ℤ) : ZMod 2) := by
  have c := congrArg (fun z : ℤ => (z:ZMod 2)) (Int.mul_ediv_add_emod x (k:ℤ))
  have co : ((↑k:ℤ):ZMod 2) = 1 := cast_odd (by exact_mod_cast o)
  simp only [Int.cast_add,Int.cast_mul,co,one_mul] at c
  rw [← c,add_assoc,twice,add_zero]

theorem residues_eq (M : Finset ℕ) (k : ℕ) (xy : x ≡ y [ZMOD (k:ℤ)]) :
    residues M k x = residues M k y := by
  refine sum_congr rfl fun j _ => ?_
  have e : x*j%(k:ℤ) = y*j%(k:ℤ) := xy.mul_right _
  rw [e]

theorem change_eq (M : Finset ℕ) (o : Odd k) (x : ℤ) (u : Multiplier k) :
    changes M k x u = residues M k (u.val*x) + residues M k x := by
  unfold changes floors residues
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold DropThree.term
  rw [parity o,parity o,mul_assoc,Int.cast_mul u.val,cast_odd u.property.1,one_mul]
  exact (by decide : ∀ a b c : ZMod 2, a+b+(a+c)=b+c) _ _ _

theorem joint_eq (M : Finset ℕ) (o : Odd k) (ts : List ℤ) (x : ℤ) (u : Multiplier k) :
    joint ts (changes M k) x u = joint ts (residues M k) (u.val*x) +
      joint ts (residues M k) x := by
  induction ts generalizing x with
  | nil => exact change_eq M o x u
  | cons t ts ih =>
    change joint ts (changes M k) (t*x) u + joint ts (changes M k) x u =
      (joint ts (residues M k) (t*(u.val*x)) + joint ts (residues M k) (u.val*x)) +
      (joint ts (residues M k) (t*x) + joint ts (residues M k) x)
    rw [ih,ih,mul_left_comm t]
    exact add_add_add_comm _ _ _ _

theorem respect (M : Finset ℕ) (k : ℕ) (ts : List ℤ) (xy : x ≡ y [ZMOD (k:ℤ)]) :
    joint ts (residues M k) x = joint ts (residues M k) y := by
  induction ts generalizing x y with
  | nil => exact residues_eq M k xy
  | cons t ts ih => exact congrArg₂ (· + ·) (ih (xy.mul_left t)) (ih xy)

theorem orbit (hk : 0 < k) (o : Odd k) (eq : x.natAbs.gcd k = y.natAbs.gcd k) :
    ∃ u : Multiplier k, x ≡ u.val*y [ZMOD (k:ℤ)] := by
  letI : NeZero k := ⟨hk.ne'⟩
  obtain ⟨v,av⟩ := UnitOrbit.as_unit hk x
  obtain ⟨w,bw⟩ := UnitOrbit.as_unit hk y
  let r := v*w⁻¹
  have c : (↑(r:ZMod k).val : ℤ).natAbs.Coprime k := by
    rw [Int.natAbs_natCast,ZMod.isUnit_iff_coprime _ _ |>.symm,ZMod.natCast_zmod_val]
    exact r.isUnit
  have e : x ≡ (r:ZMod k).val*y [ZMOD (k:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
      av,bw,eq,← mul_assoc,← Units.val_mul,show r*w=v by simp [r]]
  obtain ⟨u,ou,ue⟩ := lift_odd o (r:ZMod k).val
  exact ⟨⟨u,ou,(gcd_eq ue).trans c⟩,e.trans (ue.symm.mul_right _)⟩

/-- Simultaneous vanishing of all the floor tests is exactly constancy of the
transformed residue vector on each gcd class. No squarefreeness is required. -/
theorem exact_test (M : Finset ℕ) (hk : 0 < k) (o : Odd k) (ts : List ℤ) :
    joint ts (changes M k) = 0 ↔ ∀ a b : ℤ, a.natAbs.gcd k = b.natAbs.gcd k →
      joint ts (residues M k) a = joint ts (residues M k) b := by
  constructor
  · intro h a b e
    obtain ⟨u,eq⟩ := orbit hk o e
    rw [respect M k ts eq]
    apply add_right_cancel (b := joint ts (residues M k) b)
    rw [← joint_eq M o, h,twice]
    rfl
  · intro h
    funext a u
    rw [joint_eq M o,h _ a (by rw [Int.natAbs_mul,u.property.2.gcd_mul_left_cancel]),twice]
    rfl


theorem projection (M : Finset ℕ) {g d : ℕ} (og : Odd g) (ts : List ℤ) (x : ℤ) :
    joint ts (residues M (g*d)) (g*x) = joint ts (residues M d) x := by
  induction ts generalizing x with
  | nil =>
    change residues M (g*d) (g*x) = residues M d x
    refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc,Nat.cast_mul,Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast og.pos),
      Int.cast_mul,cast_odd (by exact_mod_cast og),one_mul]
  | cons t ts ih =>
    change joint ts (residues M (g*d)) (t*(g*x)) + joint ts (residues M (g*d)) (g*x) =
      joint ts (residues M d) (t*x) + joint ts (residues M d) x
    rw [mul_left_comm t,ih,ih]

theorem gcd_reduce {g : ℕ} (hk : 0 < k) (e : x.natAbs.gcd k = g) :
    (x / (g:ℤ)).natAbs.Coprime (k/g) ∧ g*(x/(g:ℤ)) = x := by
  have dvd : (g:ℤ) ∣ x := Int.natCast_dvd.mpr (e ▸ Nat.gcd_dvd_left _ _)
  refine ⟨?_,Int.mul_ediv_cancel' dvd⟩
  rw [Int.natAbs_ediv_of_dvd dvd,Int.natAbs_natCast,← e]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hk)

/-- Full divisor formulation. The harmless divisor 1 has identically zero vector. -/
theorem divisor_test (M : Finset ℕ) (hk : 0 < k) (o : Odd k) (ts : List ℤ) :
    joint ts (changes M k) = 0 ↔ ∀ d : ℕ, d ∣ k → ∀ a b : ℤ,
      a.natAbs.Coprime d → b.natAbs.Coprime d →
      joint ts (residues M d) a = joint ts (residues M d) b := by
  rw [exact_test M hk o]
  constructor
  · intro h d hdk a b ca cb
    obtain ⟨g,rfl⟩ := hdk
    rw [mul_comm d g] at h o
    have og := Odd.of_dvd_nat o (dvd_mul_right g d)
    rw [← projection M og ts a,← projection M og ts b]
    apply h
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_mul_left,Nat.gcd_mul_left,
      ca.gcd_eq_one,cb.gcd_eq_one]
  · intro h a b e
    let g := b.natAbs.gcd k
    have dg : g ∣ k := Nat.gcd_dvd_right _ _
    have og := Odd.of_dvd_nat o dg
    obtain ⟨ca,ea⟩ := gcd_reduce hk (show a.natAbs.gcd k = g from e)
    obtain ⟨cb,eb⟩ := gcd_reduce hk (show b.natAbs.gcd k = g from rfl)
    have q := h (k/g) (Nat.div_dvd_of_dvd dg) _ _ ca cb
    rw [← projection M og ts (a/↑g),← projection M og ts (b/↑g),Nat.mul_div_cancel' dg,ea,eb] at q
    exact q

def quarter (k : ℕ) := (places k).filter (fun j => k < 4*j)

theorem quarter_eq (k : ℕ) (x : ℤ) : floors (quarter k) k x = upper k x := by
  unfold floors quarter upper
  rw [sum_filter]
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp

theorem periodic_quarter {v : ℤ} (e : Periodic v (changes (quarter k) k)) :
    QuarterTransport.Period k v := by
  intro x u _ _ ou cu
  have q := congrFun (e x) (⟨u,ou,cu⟩ : Multiplier k)
  simpa only [changes,quarter_eq] using q

theorem shift_eq (M : Finset ℕ) (o : Odd k) {t v : ℤ} (e : t ≡ v [ZMOD (k:ℤ)]) (x : ℤ) :
    changes M k (t*x) = changes M k (v*x) := by
  funext u
  rw [change_eq M o,change_eq M o,residues_eq M k ((e.mul_right x).mul_left u.val),
    residues_eq M k (e.mul_right x)]

theorem square_sign {t v : ℤ} (e : t ≡ v [ZMOD (k:ℤ)] ∨ t ≡ -v [ZMOD (k:ℤ)]) :
    t^2 ≡ v^2 [ZMOD (k:ℤ)] := by
  rcases e with e|e
  · exact e.pow 2
  · simpa only [neg_sq] using e.pow 2


/-- The common-action test can use powers modulo sign, even though the
actual shifts in the calculation are integral. -/
theorem signed_common (M : Finset ℕ) (o : Odd k) (v : ℤ) (ts : List ℤ)
    (nt : ¬ Periodic (v^2) (changes M k))
    {r : ℕ} (or' : Odd r) (order : v^r ≡ 1 [ZMOD (k:ℤ)] ∨ v^r ≡ -1 [ZMOD (k:ℤ)])
    (common : ∀ t ∈ ts, ∃ n : ℕ, t^n ≡ v [ZMOD (k:ℤ)] ∨ t^n ≡ -v [ZMOD (k:ℤ)]) :
    joint ts (changes M k) ≠ 0 := by
  apply joint_survives or' _ nt
  · intro t ht
    obtain ⟨n,e⟩ := common t ht
    exact ⟨n*2,shift_eq M o (by rw [pow_mul]; exact (square_sign e).symm)⟩
  · intro x
    have e : (v^2)^r ≡ 1 [ZMOD (k:ℤ)] := by
      rw [← pow_mul,mul_comm 2,pow_mul]
      simpa only [one_pow] using square_sign order
    rw [shift_eq M o e,one_mul]

/-- For the upper quarter at odd squarefree composite level, if doubling
has odd order modulo sign, then no list of multipliers whose individual
powers reach doubling up to sign can cancel all the changes. -/
theorem doubling_survives (hk : 0 < k) (o : Odd k) (sf : Squarefree k)
    (size : 2 ≤ k.primeFactors.card) (ts : List ℤ)
    {r : ℕ} (or' : Odd r)
    (order : (2:ℤ)^r ≡ 1 [ZMOD (k:ℤ)] ∨ (2:ℤ)^r ≡ -1 [ZMOD (k:ℤ)])
    (common : ∀ t ∈ ts, ∃ n : ℕ, t^n ≡ 2 [ZMOD (k:ℤ)] ∨ t^n ≡ -2 [ZMOD (k:ℤ)]) :
    joint ts (changes (quarter k) k) ≠ 0 := by
  apply signed_common _ o 2 ts _ or' order common
  intro per
  obtain ⟨v,ov,ev⟩ := lift_odd o ((2:ℤ)^2)
  have cv : v.natAbs.Coprime k := by
    rw [Nat.Coprime,gcd_eq ev,Int.natAbs_pow]
    exact (Nat.coprime_two_left.mpr o).pow_left 2
  have pv : QuarterTransport.Period k v := periodic_quarter (by
    intro x
    rw [shift_eq _ o ev,per x])
  obtain ⟨j,ej⟩ := or'
  apply QuarterTwo.no_period_all hk o sf size ov cv (j+1) _ pv
  have e := ev.pow (j+1)
  rw [←pow_mul,show 2*(j+1)=r+1 by omega,pow_succ] at e
  rcases order with ord|ord
  · left;exact e.trans (by simpa only [one_mul] using ord.mul_right 2)
  · right;exact e.trans (by simpa only [neg_one_mul] using ord.mul_right 2)

end Masks
end FirstPrimes.BinaryIntervals
