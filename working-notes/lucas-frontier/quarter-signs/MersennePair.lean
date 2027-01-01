import LayerPrimitive
open LayerPrimitive

namespace MersennePair

def M (n : Nat) := 2^n - 1

theorem Mplus (n : Nat) : M n + 1 = 2^n :=
  Nat.sub_add_cancel (Nat.pow_pos (by decide))

theorem formula (n : Nat) : U 3 2 n = (M n : Int) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    have h := formula n
    have j := formula (n+1)
    rw [recU,j,h]
    have a := Mplus n
    have b := Mplus (n+1)
    have c := Mplus (n+2)
    rw [Nat.pow_succ] at b
    rw [Nat.pow_succ, Nat.pow_succ] at c
    omega

theorem castM (n : Nat) : (U 3 2 n).natAbs = M n := by
  rw [formula,Int.natAbs_natCast]

def geo (b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => geo b k * b + 1

theorem factor (n k : Nat) : M (n*k) = M n * geo (2^n) k := by
  induction k with
  | zero => simp [M,geo]
  | succ k ih =>
    have ha := Mplus (n*(k+1))
    rw [Nat.mul_succ,Nat.pow_add,← Mplus (n*k),ih] at ha
    rw [Nat.mul_succ n k,geo,Nat.mul_add (M n),Nat.mul_one,← Nat.mul_assoc]
    rw [Nat.add_mul,Nat.one_mul] at ha
    have := Mplus n
    omega

variable {r p q w n : Nat}

theorem factor_unit (hr : Prime r) (h : r ∣ M n) (hn : ¬r ∣ p) :
    ¬r ∣ geo (2^n) p := by
  have h1 : 2^n % r = 1 := by
    rw [← Mplus n, Nat.add_mod,Nat.mod_eq_zero_of_dvd h, Nat.zero_add,
      Nat.mod_eq_of_lt hr.1,Nat.mod_eq_of_lt hr.1]
  have eq (k : Nat) : geo (2^n) k % r = k % r := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [geo,Nat.add_mod,Nat.mul_mod,ih,h1,Nat.mul_one,Nat.mod_mod,
        ← Nat.add_mod]
  intro he
  exact hn (Nat.dvd_of_mod_eq_zero ((eq p).symm.trans (Nat.mod_eq_zero_of_dvd he)))

def Sq (n : Nat) := ∃ s : Nat, n % 257 = s*s % 257

theorem nod (hr : Prime r) : ¬ (r:Int) ∣ (3:Int)^2-4*2 := by
  intro h
  have hu : r ∣ 1 := (cast_dvd.mpr h)
  exact Nat.ne_of_gt hr.1 (Nat.eq_one_of_dvd_one hu)

theorem common (hr : Prime r) (hw : 0<w) (hp : Prime p) (hq : Prime q)
    (ne : p ≠ q) (a : r ∣ M (w*p)) (b : r ∣ M (w*q)) : r ∣ M w := by
  have law {d : Nat} : r ∣ M d ↔ (r:Int) ∣ U 3 2 d := by
    rw [← castM,cast_dvd]
  obtain ⟨m,_,_,hm⟩ := firstLaw hr (nod hr) (Nat.mul_pos hw (by have := hp.1;omega)) (law.mp a)
  have co : p.gcd q = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p q) with he|he
    · exact he
    have hh := Nat.gcd_dvd_right p q
    rw [he] at hh
    exact False.elim (ne ((hq.2 _ hh).resolve_left (by have := hp.1;omega)))
  rw [law,hm]
  have t := Nat.dvd_gcd ((hm _).mp (law.mp a)) ((hm _).mp (law.mp b))
  rwa [Nat.gcd_mul_left,co,Nat.mul_one] at t

theorem remove (hr : Prime r) {x y : Nat} (hy : ¬r ∣ y) (o : OddAt r (x*y)) :
    OddAt r x := by
  obtain ⟨i,h1,h2⟩ := o.exact hr
  rw [Nat.mul_comm x y,hr.cancel hy] at h1 h2
  exact exact_odd hr h1 h2

theorem pair_cancel (hr : Prime r) (h : r ∣ M (w*p))
    (no : ¬r ∣ q) {a : Nat} (ha : ¬r ∣ a)
    (o : OddAt r (M (w*p)*M (w*p*q)*a)) : False := by
  rw [factor (w*p) q,← Nat.mul_assoc,Nat.mul_assoc (M (w*p)*M (w*p))] at o
  have hfree : ¬ r ∣ geo (2^(w*p)) q * a :=
    fun t => (hr.split t).elim (factor_unit hr h no) ha
  exact odd_nonsquare hr (remove hr hfree o) ⟨_,rfl⟩

theorem prior (hr : Prime r) (hw : 0<w) (hp : Prime p) (hq : Prime q)
    (ne : p ≠ q) (np : ¬r ∣ p) (nq : ¬r ∣ q)
    (o : OddAt r (M w * M (w*p) * M (w*q) * M (w*p*q))) :
    ¬ r ∣ M (w*p) := by
  intro h
  by_cases b : r ∣ M (w*q)
  · have hw' := common hr hw hp hq ne h b
    have hfree : ¬r ∣ geo (2^w) p * geo (2^(w*q)) p :=
      fun t => (hr.split t).elim (factor_unit hr hw' np) (factor_unit hr b np)
    rw [Nat.mul_right_comm w p q,factor w p,factor (w*q) p] at o
    rw [show M w*(M w*geo (2^w) p)*M (w*q)*(M (w*q)*geo (2^(w*q)) p) =
        M w*M (w*q)*(M w*M (w*q))*(geo (2^w) p * geo (2^(w*q)) p) by ac_rfl] at o
    exact odd_nonsquare hr (remove hr hfree o) ⟨_,rfl⟩
  have a : ¬r ∣ M w := fun z => b (by rw [factor];exact Nat.dvd_mul_right_of_dvd z _)
  apply pair_cancel hr h nq (a:=M w*M (w*q)) (fun d => (hr.split d).elim a b)
  rw [show M (w*p)*M (w*p*q)*(M w*M (w*q)) = M w*M (w*p)*M (w*q)*M (w*p*q) by ac_rfl]
  exact o

theorem Mres (n : Nat) : M n % 257 = M (n%16) % 257 := by
  have h : (2:Nat)^n % 257 = 2^(n%16) % 257 := by
    conv => lhs; rw [← Nat.mod_add_div n 16,Nat.pow_add,Nat.pow_mul,Nat.mul_mod]
    rw [Nat.pow_mod (2^16),show (2:Nat)^16 %257=1 by decide,Nat.one_pow]
    simp
  have h1 := Mplus n
  have h2 := Mplus (n%16)
  omega

def Good (p : Nat) := p%8=3 ∨ p%8=5
instance (p : Nat) : Decidable (Good p) := by unfold Good; infer_instance

def prod16 (a b c : Nat) : Nat :=
  (M a * M (a*b%16) * M (a*c%16) * M (a*b%16*c%16))%257

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem table : ∀ a b c : Fin 16, a.val%2=1 → Good b.val → Good c.val →
    (prod16 a.val b.val c.val)^128%257=256 := by decide +kernel

theorem sqtable : ∀ x : Fin 257, (x.val*x.val%257)^128%257 ≠ 256 := by decide +kernel

theorem nonsq (hw : w%2=1) (gp : Good p) (gq : Good q) :
    ¬Sq (M w * M (w*p) * M (w*q) * M (w*p*q)) := by
  rintro ⟨s,h⟩
  have e : prod16 (w%16) (p%16) (q%16) = s%257*(s%257)%257 := by
    unfold prod16
    simp only [Nat.mul_mod_mod, Nat.mod_mul_mod]
    rw [← h,Nat.mul_mod (M w * M (w*p) * M (w*q)),Nat.mul_mod (M w * M (w*p)),
        Nat.mul_mod (M w), Mres w,Mres (w*p),Mres (w*q),Mres (w*p*q)]
    simp only [Nat.mul_mod_mod, Nat.mod_mul_mod]
  have u := table ⟨w%16,by omega⟩ ⟨p%16,by omega⟩ ⟨q%16,by omega⟩
      (by simp;omega) (by unfold Good at *;simp;omega) (by unfold Good at *;simp;omega)
  change (prod16 (w%16) (p%16) (q%16))^128%257=256 at u
  rw [e] at u
  exact sqtable ⟨s%257,by omega⟩ u


def fac : Nat → Int
  | 0 => 1
  | i+1 => fac i * (↑i+1)

def odds : Nat → Int
  | 0 => 1
  | i+1 => odds i * (2*↑i+1)

theorem even_fac (j : Nat) : fac (2*j) = (2:Int)^j * fac j * odds j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by omega,fac,fac,ih,Int.pow_succ,fac,odds]
    simp only [Int.natCast_add, Int.natCast_one, Int.natCast_mul]
    grind

theorem high (i j : Nat) :
    (2*((↑(i+j)):Int)+1) ∣ (-2:Int)^i*fac (i+j) - odds i * fac j := by
  induction i generalizing j with
  | zero => simp [odds]
  | succ i ih =>
    have e := ih (j+1)
    rw [show i+1+j=i+(j+1) by omega,Int.pow_succ,odds]
    have m := Int.dvd_trans e (Int.dvd_mul_left (-2) _)
    have n := Int.dvd_mul_right (2*(↑(i+(j+1)):Int)+1) (odds i * fac j)
    have l := Int.dvd_sub m n
    rw [fac.eq_2 j] at l
    simp only [Int.natCast_add,Int.natCast_one] at l ⊢
    obtain ⟨a,ha⟩ := l
    exact ⟨a, by grind⟩

theorem fac_unit (hp : Prime p) (i : Nat) (h : i<p) : ¬ (p:Int) ∣ fac i := by
  induction i with
  | zero =>
    intro d
    have dd : p ∣ 1 := cast_dvd.mpr d
    have := hp.1
    have := Nat.eq_one_of_dvd_one dd
    omega
  | succ i ih =>
    rw [fac]
    intro d
    have f := (hp.zsplit d).resolve_left (ih (by omega))
    have g : p ∣ i+1 := by
      have t := cast_dvd.mpr f
      rw [←Int.natCast_succ,Int.natAbs_natCast] at t
      exact t
    exact Nat.not_dvd_of_pos_of_lt (by omega) h g

theorem minusTwo (u : Nat) : (-2:Int)^(2*u+1) = -((2:Int)^(2*u+1)) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [show 2*(u+1)+1=2*u+1+2 by omega, Int.pow_add, Int.pow_add 2,ih]
    grind

theorem split_fac {k j h : Nat} (hh : k+j=h) (eq : k=j ∨ k=j+1) :
    fac h = (2:Int)^j * fac j * odds k := by
  rcases eq with e|e
  · rw [show h=2*j by omega,e,even_fac]
  rw [show h=2*j+1 by omega,e,fac,even_fac,odds]
  simp only [Int.natCast_mul]
  grind

theorem gauss (hp : Prime p) (h k j u : Nat) (ph : 2*h+1=p)
    (hh : k+j=h) (eq : k=j ∨ k=j+1) (ku : k=2*u+1) :
    (p:Int) ∣ (2:Int)^h + 1 := by
  have high' := high k j
  rw [hh, show 2*(↑h:Int)+1=(p:Int) by omega] at high'
  rw [show (-2:Int)^k = -((2:Int)^k) by rw [ku, minusTwo]] at high'
  have l := Int.dvd_trans high' (Int.dvd_mul_left ((-1:Int)*2^j) _)
  have hf := split_fac hh eq
  have d : (p:Int) ∣ fac h * ((2:Int)^h + 1) := by
    obtain ⟨a,ha⟩ := l
    refine ⟨a,?_⟩
    rw [←ha,show (2:Int)^h=2^k*2^j by rw [←Int.pow_add,hh]]
    grind
  exact (hp.zsplit d).resolve_left (fac_unit hp _ (by omega))

theorem powCong (x y : Int) (e : x%p=y%p) (i : Nat) : x^i%p=y^i%p := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Int.pow_succ,Int.pow_succ y,Int.mul_emod,ih,e,←Int.mul_emod]

theorem minus_one (n : Nat) (h : n%2=1) : (-1:Int)^n = -1 := by
  have e (k : Nat) : (-1:Int)^(2*k+1) = -1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2*(k+1)+1=2*k+1+2 by omega, Int.pow_add,ih]
      rfl
  rw [show n=2*(n/2)+1 by omega]
  exact e _

theorem powComm (x : Int) (a b : Nat) : (x^a)^b = x^(a*b) := by
  induction b with
  | zero => simp
  | succ i ih => rw [Int.pow_succ _ i,ih,Nat.mul_succ, Int.pow_add]

theorem no_return (hp : Prime p) (gp : Good p) (hn : n%2=1) : ¬p ∣ M n := by
  let u := p/8
  let h := p/2
  have hh : (p:Int) ∣ (2:Int)^h+1 := by
    unfold Good at gp
    dsimp [h]
    rcases gp with g|g
    · exact gauss hp _ (2*u+1) (2*u) u (by omega) (by dsimp [u];omega) (by omega) rfl
    exact gauss hp _ (2*u+1) (2*u+1) u (by omega) (by dsimp [u];omega) (Or.inl rfl) rfl
  intro hd
  have e : ((2:Int)^h) % p = (-1:Int) % p := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.sub_neg]
    exact Int.emod_eq_zero_of_dvd hh
  have d : ((2:Int)^n) % p = (1:Int) % p := by
    have div : (p:Int) ∣ (M n : Int) := by exact Int.ofNat_dvd.mpr hd
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hh : (M n : Int) + 1 = (2:Int)^n := by
      have he := congrArg Int.ofNat (Mplus n)
      simpa using he
    rw [←hh,Int.add_sub_cancel]
    exact Int.emod_eq_zero_of_dvd div
  have k := powCong _ _ e n
  have l := powCong _ _ d h
  rw [powComm,minus_one n hn] at k
  rw [powComm,Nat.mul_comm n h,k,Int.one_pow,Int.emod_eq_emod_iff_emod_sub_eq_zero] at l
  have t : p ∣ 2 := cast_dvd.mpr (Int.dvd_of_emod_eq_zero l)
  have := Nat.le_of_dvd (by decide : 0<2) t
  unfold Good at gp
  omega

theorem free_product (hp : Prime p) (gp : Good p) (hw : w%2=1) (hq : q%2=1) :
    ¬p ∣ M w * M (w*p) * M (w*q) * M (w*p*q) := by
  have h : p%2=1 := by unfold Good at gp;omega
  have a : (w*p)%2=1 := by rw [Nat.mul_mod,h,hw]
  have b : (w*q)%2=1 := by rw [Nat.mul_mod,hq,hw]
  have c : (w*p*q)%2=1 := by rw [Nat.mul_mod,hq,a]
  intro f
  rcases hp.split f with f|f
  · rcases hp.split f with f|f
    · exact (hp.split f).elim (no_return hp gp hw) (no_return hp gp a)
    exact no_return hp gp b f
  exact no_return hp gp c f

theorem corner (hp : Prime p) (hq : Prime q) (ne : p ≠ q) (gp : Good p) (gq : Good q) (wo : w%2=1)
    (hw : 0<w)
    (h : ¬Sq (M w * M (w*p) * M (w*q) * M (w*p*q))) :
    ∃ r, Prime r ∧ OddAt r (M (w*p*q)) ∧ ¬r ∣ M (w*p) ∧ ¬r ∣ M (w*q) := by
  obtain ⟨r,hr,o⟩ := nonsquare_odd (n:=M w * M (w*p) * M (w*q) * M (w*p*q))
    (by rintro ⟨u,hu⟩;exact h ⟨u,by rw [hu]⟩)
  have d : r ∣ M w * M (w*p) * M (w*q) * M (w*p*q) := by
    obtain ⟨i,t,e,_⟩ := o
    rw [e,Nat.pow_succ]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _
  have np : ¬r ∣ p := by
    intro div
    rw [(hp.2 _ div).resolve_left (by have := hr.1;omega)] at d
    exact free_product hp gp wo (by unfold Good at gq;omega) d
  have nq : ¬r ∣ q := by
    intro div
    rw [(hq.2 _ div).resolve_left (by have := hr.1;omega),
        Nat.mul_right_comm w p q,Nat.mul_right_comm (M w) (M (w*p)) (M (w*q))] at d
    exact free_product hq gq wo (by unfold Good at gp;omega) d
  have a := prior hr hw hp hq ne np nq o
  have b : ¬r ∣ M (w*q) := by
    apply prior hr hw hq hp (Ne.symm ne) nq np
    rw [Nat.mul_right_comm w q p, Nat.mul_right_comm (M w) (M (w*q)) (M (w*p))]
    exact o
  have z : ¬r ∣ M w := fun d => a (by rw [factor]; exact Nat.dvd_mul_right_of_dvd d _)
  have clean : ¬r ∣ M w * M (w*p) * M (w*q) :=
    fun d => (hr.split d).elim (fun t => (hr.split t).elim z a) b
  rw [Nat.mul_comm _ (M (w*p*q))] at o
  have top := remove hr clean o
  exact ⟨r,hr,top,a,b⟩

theorem geometric (s n : Nat) :
    ((2:Int)^s-1) * U ((2:Int)^s+1) ((2:Int)^s) n = ((2:Int)^s)^n-1 := by
  match n with
  | 0 => simp [U]
  | 1 => simp [U]; rw [Int.pow_succ _ 0, Int.pow_zero, Int.one_mul]
  | n+2 =>
    have h := geometric s n
    have j := geometric s (n+1)
    rw [recU,Int.pow_succ _ (n+1)]
    rw [Int.pow_succ _ n] at j
    rw [Int.pow_succ _ n]
    grind

theorem scaled (s n : Nat) :
    M (s*n) = M s * (U ((2:Int)^s+1) ((2:Int)^s) n).natAbs := by
  have e (i : Nat) : (M i:Int) = (2:Int)^i-1 := by
    have he := congrArg Int.ofNat (Mplus i)
    simp at he
    omega
  have he := geometric s n
  rw [powComm,←e,←e] at he
  have hh := congrArg Int.natAbs he
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hh.symm

theorem transfer (s : Nat) (hs : s%2=1) (hp : Prime p) (hq : Prime q)
    (ne : p ≠ q) (gp : Good p) (gq : Good q) (wo : w%2=1)
    (support : ∀ t, Prime t → t ∣ w → t=p ∨ t=q) :
    HasWitness ((2:Int)^s+1) ((2:Int)^s) (w*p*q) := by
  have sw : (s*w)%2=1 := by rw [Nat.mul_mod,hs,wo]
  have hw : 0<w := by omega
  obtain ⟨r,hr,top,a,b⟩ := corner hp hq ne gp gq sw (by omega) (nonsq sw gp gq)
  rw [Nat.mul_assoc s w p,scaled] at a
  rw [Nat.mul_assoc s w q,scaled] at b
  have unit : ¬ r ∣ M s := fun h => a (Nat.dvd_mul_right_of_dvd h _)
  have noP := fun h => a (Nat.dvd_mul_left_of_dvd h (M s))
  have noQ := fun h => b (Nat.dvd_mul_left_of_dvd h (M s))
  have disc : ¬(r:Int) ∣ ((2:Int)^s+1)^2-4*(2:Int)^s := by
    have he := congrArg Int.ofNat (Mplus s)
    simp at he
    rw [show ((2:Int)^s+1)^2-4*(2:Int)^s = (M s:Int)*(M s:Int) by grind]
    intro dd
    have nu : ¬(r:Int) ∣ (M s : Int) := by
      rw [← cast_dvd,Int.natAbs_natCast]
      exact unit
    exact (hr.zsplit dd).elim nu nu
  rw [Nat.mul_assoc s w p,Nat.mul_assoc s (w*p) q,scaled,Nat.mul_comm (M s)] at top
  obtain ⟨i,h1,h2⟩ := (remove hr unit top).exact hr
  have hd : (r:Int) ∣ U ((2:Int)^s+1) ((2:Int)^s) (w*p*q) :=
    cast_dvd.mp (Nat.dvd_trans (Nat.dvd_mul_left r (r^(2*i))) (by rwa [←Nat.pow_succ]))
  refine ⟨r,i,hr,disc,?_,intpow.mp h1,fun u => h2 (intpow.mpr u)⟩
  have pp : 0 < p := by have := hp.1; omega
  have pq : 0 < q := by have := hq.1; omega
  apply (maximal (Nat.mul_pos (Nat.mul_pos hw pp) pq) hr disc hd).mpr
  intro t ht dt
  have d : t=p ∨ t=q := by
    rcases ht.split dt with l|l
    · rcases ht.split l with m|m
      · exact support t ht m
      exact Or.inl ((hp.2 _ m).resolve_left (by have := ht.1;omega))
    exact Or.inr ((hq.2 _ l).resolve_left (by have := ht.1;omega))
  rw [←cast_dvd]
  rcases d with e|e
  · rw [e,Nat.mul_right_comm w p q,Nat.mul_div_cancel _ pp]
    exact noQ
  rw [e,Nat.mul_div_cancel _ pq]
  exact noP

theorem tower (s : Nat) (hs : s%2=1) (hp : Prime p) (hq : Prime q) (ne : p ≠ q)
    (gp : Good p) (gq : Good q) (a b : Nat) :
    HasWitness ((2:Int)^s+1) ((2:Int)^s) (p^(a+1)*q^(b+1)) := by
  have hp2 : p%2=1 := by unfold Good at gp; omega
  have hq2 : q%2=1 := by unfold Good at gq; omega
  have hh : (p^a*q^b)%2=1 := by
    rw [Nat.mul_mod,Nat.pow_mod p,Nat.pow_mod q,hp2,hq2,Nat.one_pow,Nat.one_pow]
  rw [Nat.pow_succ,Nat.pow_succ, show p^a*p*(q^b*q)=p^a*q^b*p*q by ac_rfl]
  refine transfer s hs hp hq ne gp gq hh ?_
  intro t ht d
  rcases ht.split d with left|right
  · have tp : t ∣ p := Classical.byContradiction fun no => ht.powfree no a left
    exact Or.inl ((hp.2 _ tp).resolve_left (by have := ht.1;omega))
  have tq : t ∣ q := Classical.byContradiction fun no => ht.powfree no b right
  exact Or.inr ((hq.2 _ tq).resolve_left (by have := ht.1;omega))

#print axioms no_return
theorem main (hp : Prime p) (hq : Prime q) (ne : p ≠ q)
    (gp : Good p) (gq : Good q) (a b : Nat) :
    HasWitness 3 2 (p^(a+1)*q^(b+1)) :=
  tower 1 rfl hp hq ne gp gq a b

#print axioms tower
#print axioms main
end MersennePair
