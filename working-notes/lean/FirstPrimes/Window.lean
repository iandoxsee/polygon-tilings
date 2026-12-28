import FirstPrimes.Assembly

/-! Period and reflection of a difference of floors. -/
namespace FirstPrimes.Window
open FirstPrimes.SignAudit FirstPrimes.DropThree Finset

variable {d q s : ℕ} {x u : ℤ}

def delta (d : ℕ) (x u : ℤ) (j : ℕ) := term d (x*u) j + term d x j
def f (d : ℕ) (x u : ℤ) (j : ℕ) := if d.Coprime j then delta d x u j else 0
def pre (g : ℕ → ZMod 2) (n : ℕ) := ∑ i ∈ range (n+1), g i

theorem unit_mul (nx : ¬ (d:ℤ) ∣ x) (cu : u.natAbs.Coprime d) : ¬(d:ℤ) ∣ x*u := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_mul]
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at nx
  exact fun t => nx (cu.symm.dvd_of_dvd_mul_right t)

theorem congr_arg (hd : 1<d) (ou : Odd u) (nx : ¬(d:ℤ) ∣ x) (cu : u.natAbs.Coprime d)
    {i j : ℕ} (co : d.Coprime i) (eq : (i:ℤ) ≡ j [ZMOD (d:ℤ)] ∨ -(i:ℤ) ≡ j [ZMOD (d:ℤ)]) :
    delta d x u j = delta d x u i := by
  have h : (0:ℤ)<d := by omega
  have plus (a b : ℤ) (k : ℕ) (e : (j:ℤ)=k+d*b) :
      term d a j = term d a k + ↑(a*b) := by
    unfold term
    rw [e,show a*((k:ℤ)+d*b) = a*k+d*(a*b) by ring,Int.add_mul_ediv_left _ _ h.ne',Int.cast_add]
  have minus (a b : ℤ) (n : ¬ (d:ℤ) ∣ a) (e : (j:ℤ)= -↑i+d*b) :
      term d a j = -term d a i - 1 + ↑(a*b) := by
    have nd : ¬(d:ℤ) ∣ a*(i:ℤ) := fun t => n (co.isCoprime.dvd_of_dvd_mul_right t)
    unfold term
    rw [e,show a*(-(i:ℤ)+d*b) = -(a*i)+d*(a*b) by ring,Int.add_mul_ediv_left _ _ h.ne',
      Int.neg_ediv,if_neg nd,Int.sign_eq_one_of_pos h]
    push_cast;rfl
  have same (b : ℤ) : (↑(x*u*b):ZMod 2) = ↑(x*b) := by
    have eu : (u:ZMod 2) = 1 := by
      obtain ⟨t,r⟩ := ou
      rw [r];push_cast;simp [show (2:ZMod 2)=0 by decide]
    push_cast;rw [eu,mul_one]
  unfold delta
  rcases eq with eq|eq <;> obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp eq
  · have e := sub_eq_iff_eq_add'.mp hb
    rw [plus _ b i e,plus x b i e,same]
    exact (by decide : ∀ a b c : ZMod 2, a+c+(b+c)=a+b) _ _ _
  · have e := sub_eq_iff_eq_add'.mp hb
    rw [minus _ b (unit_mul nx cu) e,minus _ b nx e,same]
    exact (by decide : ∀ a b c : ZMod 2, -a-1+c+(-b-1+c)=a+b) _ _ _

structure Symm (d : ℕ) (g : ℕ → ZMod 2) : Prop where
  zero : g 0 = 0
  period : ∀ j, g (j+d)=g j
  flip : ∀ j, j≤d → g (d-j)=g j

theorem symm (hd : 1<d) (ou : Odd u) (nx : ¬(d:ℤ) ∣ x) (cu : u.natAbs.Coprime d) :
    Symm d (f d x u) := by
  constructor
  · simp [f,hd.ne']
  · intro j
    simp only [f,Nat.coprime_add_self_right]
    split
    next c => exact congr_arg hd ou nx cu c (.inl (by
      rw [Int.modEq_iff_dvd,Nat.cast_add];simp))
    rfl
  · intro j le
    simp only [f,Nat.coprime_self_sub_right le]
    split
    next c => exact congr_arg hd ou nx cu c (.inr (by
      rw [Int.modEq_iff_dvd,Nat.cast_sub le];exact ⟨1,by ring⟩))
    rfl

variable {g : ℕ → ZMod 2}

theorem full (hd : 1<d) (o : Odd d) (s : Symm d g) :
    (∑ i ∈ range d, g i) = 0 := by
  apply sum_involution (fun i _ => if i=0 then 0 else d-i)
  · intro i hi
    rw [mem_range] at hi
    split
    next e => rw [e,s.zero,add_zero]
    rw [s.flip i hi.le]
    exact (by decide : ∀ a : ZMod 2, a+a=0) _
  · intro i hi ne
    rw [mem_range] at hi
    have nz : i≠0 := by rintro rfl;exact ne s.zero
    rw [Nat.odd_iff] at o
    split <;> omega
  · intro i hi
    rw [mem_range]
    split <;> omega
  · intro i hi
    rw [mem_range] at hi
    split_ifs <;> omega

theorem shift (hd : 1<d) (o : Odd d) (s : Symm d g) (k n : ℕ) :
    pre g (k*d+n) = pre g n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,add_right_comm]
    change (∑ i ∈ range (k*d+n+d+1), g i) = _
    rw [show k*d+n+d+1 = d+(k*d+n+1) by omega,sum_range_add,full hd o s,zero_add,← ih]
    apply sum_congr rfl
    exact fun i _ => by rw [add_comm d,s.period]

theorem reflect_pre (hd : 1<d) (o : Odd d) (s : Symm d g) (n : ℕ) (hn : n<d) :
    pre g (d-1-n) = pre g n := by
  induction n with
  | zero =>
    rw [pre,show d-1-0+1=d by omega,full hd o s];simp [pre,s.zero]
  | succ n ih =>
    have a := ih (by omega)
    rw [pre,show d-1-n+1=(d-1-(n+1)+1)+1 by omega,sum_range_succ,
      show d-1-(n+1)+1=d-(n+1) by omega,s.flip _ hn.le] at a
    rw [pre,pre,sum_range_succ (n:=n+1)]
    rw [pre] at a
    rw [show d-1-(n+1)+1=d-(n+1) by omega,← a]
    exact (by decide : ∀ a b : ZMod 2, a=a+b+b) _ _

def window (n d : ℕ) := (range n).filter (fun j => d.Coprime j ∧ n<6*j ∧ 2*j<n)

theorem unroll {n : ℕ} (o : Odd n) (d : ℕ) (x u : ℤ) :
    ∑ i ∈ window n d, delta d x u i = pre (f d x u) (n/2) - pre (f d x u) (n/6) := by
  have eq : window n d = (Ico (n/6+1) (n/2+1)).filter (fun j => d.Coprime j) := by
    ext j
    simp only [window,mem_range,mem_filter,mem_Ico]
    rw [Nat.odd_iff] at o
    omega
  rw [eq,sum_filter]
  exact sum_Ico_eq_sub (f d x u) (by omega : n/6+1 ≤ n/2+1)

theorem extend (hd : 1<d) (o : Odd d) (os : Odd s) (ns : ¬3 ∣ s)
    (ou : Odd u) (nx : ¬(d:ℤ) ∣ x) (cu : u.natAbs.Coprime d) :
    ∑ i ∈ window (d*s) d, delta d x u i = ∑ i ∈ window d d, delta d x u i := by
  have sy := symm hd ou nx cu
  rw [unroll (o.mul os),unroll o]
  have ot := Nat.odd_iff.mp os
  have od := Nat.odd_iff.mp o
  rcases (show (∃ k, s=6*k+1) ∨ (∃ k, s=6*k+5) by
    have c : s%6=1 ∨ s%6=5 := by omega
    exact c.imp (fun h => ⟨s/6,by omega⟩) (fun h => ⟨s/6,by omega⟩)) with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [show d*(6*k+1)=6*(k*d)+d by ring,
        show (6*(k*d)+d)/2=3*k*d+d/2 by rw [mul_assoc 3];omega,
        show (6*(k*d)+d)/6=k*d+d/6 by omega,shift hd o sy,shift hd o sy]
  · rw [show d*(6*k+5)=6*(k*d)+5*d by ring,
        show (6*(k*d)+5*d)/2=(3*k+2)*d+(d-1-d/2) by rw [add_mul,mul_assoc 3];omega,
        show (6*(k*d)+5*d)/6=k*d+(d-1-d/6) by omega,shift hd o sy,shift hd o sy,
        reflect_pre hd o sy _ (by omega),reflect_pre hd o sy _ (by omega)]

theorem vanish (hd : 1<d) (o : Odd d) (pr : q.Prime) (big : 3<q) (nd : ¬q ∣ d)
    (pm : d ∣ q-1 ∨ d ∣ q+1) (b : ℕ)
    (ou : Odd u) (nx : ¬(d:ℤ) ∣ x) (cu : u.natAbs.Coprime d) :
    interval (d*q^(b+1)) ((q:ℤ)^(b+1)*x*u) + interval (d*q^(b+1)) ((q:ℤ)^(b+1)*x) = 0 := by
  have oq := pr.eq_two_or_odd'.resolve_left (by omega)
  have no : ¬3 ∣ q := fun dv => big.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp dv)
  let n := d*q^(b+1)
  have ne : n=q*(d*q^b) := by unfold n;rw [pow_succ];ring
  have eq : (window n d).filter (fun j => ¬q ∣ j) = window n n := by
    ext j
    simp only [window,mem_filter,mem_range]
    have hc : n.Coprime j ↔ d.Coprime j ∧ ¬q ∣ j := by
      unfold n
      rw [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (by omega),pr.coprime_iff_not_dvd]
    rw [hc];tauto
  have mult : ∑ i ∈ window (d*q^b) d, delta d x u i =
      ∑ j ∈ window n d with q ∣ j, delta d x u j := by
    refine sum_bij (fun i _ => q*i) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨h,c,l,r⟩ := mem_filter.mp hi
      rw [mem_range] at h
      simp only [window,mem_filter,mem_range,ne,Nat.coprime_mul_iff_right,mul_left_comm 6 q,
        mul_left_comm 2 q,Nat.mul_lt_mul_left pr.pos]
      exact ⟨⟨h,⟨(pr.coprime_iff_not_dvd.mpr nd).symm,c⟩,l,r⟩,dvd_mul_right _ _⟩
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left pr.pos e
    · intro j hj
      obtain ⟨h,⟨i,rfl⟩⟩ := mem_filter.mp hj
      simp only [window,mem_filter,mem_range,ne,Nat.coprime_mul_iff_right,mul_left_comm 6 q,
        mul_left_comm 2 q,Nat.mul_lt_mul_left pr.pos] at h
      exact ⟨i,mem_filter.mpr ⟨mem_range.mpr h.1,h.2.1.2,h.2.2⟩,rfl⟩
    · intro i hi
      symm
      apply congr_arg hd ou nx cu (mem_filter.mp hi).2.1
      rw [Nat.cast_mul]
      rcases pm with dv|dv
      · left
        have e : (1:ℤ) ≡ q [ZMOD (d:ℤ)] := by
          rw [Int.modEq_iff_dvd,← Nat.cast_one (R:=ℤ),← Nat.cast_sub (by omega : 1≤q)]
          exact_mod_cast dv
        simpa using e.mul_right (i:ℤ)
      · right
        have e : (-1:ℤ) ≡ q [ZMOD (d:ℤ)] := by
          rw [Int.modEq_iff_dvd,sub_neg_eq_add];exact_mod_cast dv
        simpa using e.mul_right (i:ℤ)
  have h := sum_filter_add_sum_filter_not (window n d) (fun j => q ∣ j) (delta d x u)
  rw [eq,← mult,extend hd o oq.pow (fun dv => no (Nat.prime_three.dvd_of_dvd_pow dv)) ou nx cu,
      show n=d*q^(b+1) from rfl,extend hd o oq.pow
        (fun dv => no (Nat.prime_three.dvd_of_dvd_pow dv)) ou nx cu] at h
  have hz := add_left_cancel (h.trans (add_zero _).symm)
  unfold interval
  rw [Int.cast_sum,Int.cast_sum,← sum_add_distrib,← hz]
  apply sum_congr rfl
  intro i _
  unfold delta term
  push_cast
  rw [mul_comm (d:ℤ) ((q:ℤ)^(b+1)),mul_assoc ((q:ℤ)^(b+1)*x),mul_assoc,mul_assoc,
    Int.mul_ediv_mul_of_pos _ _ (by positivity : (0:ℤ)<(q:ℤ)^(b+1)),
    Int.mul_ediv_mul_of_pos _ _ (by positivity : (0:ℤ)<(q:ℤ)^(b+1)),mul_assoc x u]

end FirstPrimes.Window
