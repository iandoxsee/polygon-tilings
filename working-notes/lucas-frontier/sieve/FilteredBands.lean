import ThresholdBands

/-!
Filtered transport, including endpoints equal to a multiple of the modulus.
The mask can be any binary function periodic modulo m. See trifast.md.
-/
namespace FirstPrimes.Bands.Filtered
open Finset

def Period (m : ℕ) (f : ℕ → Bit) : Prop :=
  ∀ x y : ℕ, x ≡ y [MOD m] → f x = f y

def base (f : ℕ → Bit) (b K B : ℕ) :=
  pre (fun j => f (j+1)*((K*(j+1)/b:ℕ):Bit)) B

def value (f : ℕ → Bit) (b K q D B : ℕ) :=
  ∑ j ∈ range B, f (j+1)*(((K*(j+1)+D*(j+1)/q)/b:ℕ):Bit)

lemma zero_mass {m L : ℕ} {f : ℕ → Bit} (per : Period m f) (he : Even L) (s : ℕ) :
    ∑ i ∈ range (m*L), f (s+i) = 0 := by
  obtain ⟨t,ht⟩ := he
  rw [ht,Nat.mul_add,sum_range_add,← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  have h : f (s+(m*t+i)) = f (s+i) := by
    apply per
    change (s+(m*t+i))%m=(s+i)%m
    rw [show s+(m*t+i)=s+i+m*t by omega,Nat.add_mul_mod_self_left]
  rw [h,← two_mul,show (2:Bit)=0 by decide,zero_mul]

lemma base_cancel {b m L : ℕ} {f : ℕ → Bit} (hb : 0<b) (bd : b ∣ m*L)
    (per : Period m f) (he : Even L) (K : ℕ) :
    Cancels (m*L+m*L) (fun j => f (j+1)*((K*(j+1)/b:ℕ):Bit)) := by
  obtain ⟨d,hd⟩ := bd
  intro s
  rw [sum_range_add, ← sum_add_distrib]
  have pair (i : ℕ) :
      f (s+i+1)*((K*(s+i+1)/b:ℕ):Bit) +
      f (s+(m*L+i)+1)*((K*(s+(m*L+i)+1)/b:ℕ):Bit) = f ((s+1)+i)*(K*d:ℕ) := by
    have h : f (s+(m*L+i)+1) = f (s+i+1) := by
      apply per
      change (s+(m*L+i)+1)%m=(s+i+1)%m
      rw [show s+(m*L+i)+1=s+i+1+m*L by omega,Nat.add_mul_mod_self_left]
    have eq : K*(s+(m*L+i)+1)=K*(s+i+1)+b*(K*d) := by rw [hd]; ring
    rw [h,eq,Nat.add_mul_div_left _ _ hb,Nat.cast_add,← mul_add,← add_assoc,
      ← two_mul,show (2:Bit)=0 by decide,zero_mul,zero_add,show s+1+i=s+i+1 by omega]
  simp_rw [pair]
  rw [← sum_mul,zero_mass per he,zero_mul]

-- Counting positions through B from ceil(i*q/D) onwards uses (i*q-1)/D.
theorem swap {b w D q B : ℕ} {f : ℕ → Bit}
    (hb : 0<b) (hw : 0<w) (bw : b ∣ w) (per : Period w f)
    (hd : 0<D) (hq : 0<q) (K : ℕ) :
    value f b K q D B = base f b K B +
      ∑ i ∈ range (D*B/q), ∑ y ∈ range w, f y *
        (if (i+1)%b = gate K b y then
          ((((B:ℤ)-y)/w - ((((((i+1)*q-1)/D:ℕ):ℤ)-y)/w) : ℤ) : Bit) else 0) := by
  let I := D*B/q
  let rect (j i y : ℕ) := f y * (if (i+1)%b=gate K b y then
    (if ((i+1)*q-1)/D < j+1 ∧ (j+1)%w=y then (1:Bit) else 0) else 0)
  have col (j : ℕ) (hj : j ∈ range B) :
      f (j+1)*(∑ i ∈ range (D*(j+1)/q), if (K*(j+1)+(i+1))%b=0 then (1:Bit) else 0) =
      ∑ i ∈ range I, ∑ y ∈ range w, rect j i y := by
    have le : D*(j+1)/q ≤ I :=
      Nat.div_le_div_right (Nat.mul_le_mul_left D (mem_range.mp hj))
    have cell (i : ℕ) : (∑ y ∈ range w,rect j i y) =
        if i < D*(j+1)/q then f (j+1)*(if (K*(j+1)+(i+1))%b=0 then (1:Bit) else 0) else 0 := by
      rw [sum_eq_single_of_mem ((j+1)%w) (mem_range.mpr (Nat.mod_lt _ hw))]
      · have eq : ((i+1)*q-1)/D < j+1 ↔ i < D*(j+1)/q := by
          rw [Nat.div_lt_iff_lt_mul hd, ← Nat.add_one_le_iff (n:=i), Nat.le_div_iff_mul_le hq,
            Nat.mul_comm (j+1)]
          have : 0 < D*(j+1) := Nat.mul_pos hd (Nat.succ_pos j)
          omega
        have eg : gate K b ((j+1)%w) = gate K b (j+1) := by
          unfold gate
          have h : K*((j+1)%w) ≡ K*(j+1) [MOD b] :=
            (Nat.ModEq.of_dvd bw (show (j+1)%w ≡ j+1 [MOD w] from Nat.mod_mod _ _)).mul_left K
          rw [show K*((j+1)%w)%b = K*(j+1)%b from h]
        have h := per ((j+1)%w) (j+1) (Nat.mod_mod _ _)
        simp only [rect,eg,eq,and_true,h]
        simp only [zero_gate hb,gate]
        split_ifs <;> simp
      · intro y _ hy
        simp [rect,Ne.symm hy]
    simp_rw [cell]
    conv_rhs => rw [← sum_filter]
    have h : (range I).filter (fun i => i < D*(j+1)/q) = range (D*(j+1)/q) := by
      ext i; simp only [mem_filter, mem_range]; omega
    rw [h,mul_sum]
  unfold value
  simp_rw [moveFloor hb,mul_add (f _)]
  rw [sum_add_distrib]
  apply congrArg (_ + ·)
  rw [sum_congr rfl col, sum_comm]
  apply sum_congr rfl
  intro i hi
  have le : ((i+1)*q-1)/D ≤ B := by
    have hh := (Nat.le_div_iff_mul_le hq).mp (show i+1 ≤ D*B/q from mem_range.mp hi)
    exact (Nat.div_le_div_right ((Nat.sub_le _ 1).trans hh)).trans (by rw [Nat.mul_div_cancel_left _ hd])
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  by_cases e : (i+1)%b = gate K b y
  · simp only [rect,e, if_true,← mul_sum]
    rw [above hw (mem_range.mp hy) le]
  · simp [rect,e]

lemma reflect {c : ℕ} (hc : 0<c) (x : ℤ) :
    (-x-1)/c = -(x/c)-1 := by
  have hp : (0:ℤ)<c := by exact_mod_cast hc
  have := Int.mul_ediv_add_emod x c
  have := Int.emod_nonneg x hp.ne'
  have := Int.emod_lt_of_pos x hp
  apply le_antisymm
  · rw [← Int.lt_add_one_iff, sub_add_cancel, Int.ediv_lt_iff_lt_mul hp, neg_mul, mul_comm]
    omega
  · rw [Int.le_ediv_iff_mul_le hp, sub_mul, one_mul, neg_mul, mul_comm]
    omega

lemma bottom {q c a w : ℕ} (ha : 0<a) (hc : 0<c) (hq : 0<q) (p : ℤ) (neg : Bool)
    (rel : (q:ℤ) = c*p+sign neg) (i y : ℕ) :
    ((((((i+1)*q-1)/(c*a):ℕ):ℤ)-y)/w) =
    (((i:ℤ)+1)*p-a*y-(if !neg then -((i:ℤ)/c)-1 else ((i:ℤ)+1)/c)-1)/(a*w) := by
  have cp : (0:ℤ)<c := by exact_mod_cast hc
  have ap : (0:ℤ)<a := by exact_mod_cast ha
  have sub (x:ℤ) : x/a - (y:ℤ) = (x-(a:ℤ)*y)/a := by
    rw [Int.sub_ediv_of_dvd _ (dvd_mul_right (a:ℤ) (y:ℤ)), Int.mul_ediv_cancel_left _ ap.ne']
  have h : sign neg = -sign (!neg) := by cases neg <;> simp [sign]
  rw [Int.natCast_ediv, Nat.cast_sub (show 1 ≤ (i+1)*q from Nat.mul_pos (Nat.succ_pos i) hq), Nat.cast_mul,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, rel, h, ← Int.ediv_ediv cp.le,
      show ((i:ℤ)+1)*(c*p+ -sign (!neg))-1 =
        (-(((i:ℤ)+1)*sign (!neg))-1) + c*(((i:ℤ)+1)*p) by ring,
      Int.add_mul_ediv_left _ _ cp.ne', reflect hc, signed_floor (!neg) hc, sub, Int.ediv_ediv ap.le]
  congr 1
  ring

def row (f : ℕ → Bit) (a b w K : ℕ) (p B v : ℤ) (i : ℕ) : Bit :=
  ∑ y ∈ range w, f y * (if i%b=gate K b y then
    ((((B-y)/w - ((i*p-(a:ℤ)*y-v-1)/(a*w))) : ℤ):Bit) else 0)

lemma decompose {q c a b w B : ℕ} {f : ℕ → Bit}
    (ha : 0<a) (hb : 0<b) (hw : 0<w) (bw : b ∣ w) (per : Period w f)
    (hc : 0<c) (hq : 0<q) (K : ℕ) (p : ℤ) (neg : Bool) (rel : (q:ℤ) = c*p+sign neg) :
    value f b K q (c*a) B = base f b K B +
      stairs (!neg) (row f a b w K p B) c (c*a*B/q) := by
  rw [swap hb hw bw per (Nat.mul_pos hc ha) hq K]
  unfold stairs row
  simp_rw [bottom ha hc hq p neg rel]
  simp only [Nat.cast_add, Nat.cast_one]

lemma row_change {a b w : ℕ} (ha : 0<a) (hw : 0<w) (f : ℕ → Bit) (K : ℕ)
    (p B v u t : ℤ) :
    row f a b w K (p+(a:ℤ)*w*(2*u)) (B+w*(2*t)) v = row f a b w K p B v := by
  have aw : (a:ℤ)*w ≠ 0 := by positivity
  have ww : (w:ℤ) ≠ 0 := by positivity
  funext i
  unfold row
  apply sum_congr rfl
  intro y _
  split
  · rw [show B+w*(2*t)-y = B-(y:ℤ)+w*(2*t) by ring,
      Int.add_mul_ediv_left _ _ ww,
      show (i:ℤ)*(p+(a:ℤ)*w*(2*u))-a*y-v-1 =
       (i*p-(a:ℤ)*y-v-1)+(a:ℤ)*w*(2*(u*i)) by ring, Int.add_mul_ediv_left _ _ aw]
    push_cast
    rw [show (2:Bit)=0 by decide]
    ring
  · rfl

lemma mass {m : ℕ} {f : ℕ → Bit} (per : Period m f) (b : ℕ) :
    ∑ i ∈ range (m*b), f i = (b:Bit) * ∑ i ∈ range m, f i := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    exact congrArg (_ + ·) (sum_congr rfl fun i _ =>
      per (m*b+i) i (by change (m*b+i)%m = i%m; rw [Nat.mul_add_mod_self_left]))

lemma row_cancel {a b m L M d : ℕ} {f : ℕ → Bit} (ha : 0<a) (hb : 0<b) (hm : 0<m)
    (per : Period m f) (step : L=b*M) (hd : L=a*b*d) (he : Even L)
    (K : ℕ) (p B v : ℤ) : Cancels (L+L) (row f a b (m*b) K (m*p) B v) := by
  have aw : (a:ℤ)*((m*b:ℕ):ℤ) ≠ 0 := by positivity
  have two : (2:Bit)=0 := by decide
  let z := -((d:Bit)*(p:Bit))
  let E := fun (i y : ℕ) => if i%b=gate K b y then
    ((((B-y)/(m*b:ℕ) - ((i*((m:ℤ)*p)-(a:ℤ)*y-v-1)/(a*((m*b:ℕ):ℤ)))) : ℤ):Bit) else 0
  have pair (i y : ℕ) : f y*E i y + f y*E (i+L) y =
      if i%b=gate K b y then f y*z else 0 := by
    have mo : (i+L)%b = i%b := by rw [step, Nat.add_mul_mod_self_left]
    unfold E
    rw [mo,← mul_add]
    split
    · have h : ((i:ℤ)+L)*(m*p) - (a:ℤ)*y-v-1 =
          (i*(m*p)-(a:ℤ)*y-v-1) + ((a:ℤ)*((m*b:ℕ):ℤ))*(d*p) := by rw [hd]; push_cast; ring
      rw [Nat.cast_add,h,Int.add_mul_ediv_left _ _ aw]
      apply congrArg (f y * ·)
      unfold z
      rw [Int.cast_sub,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast]
      generalize (((B-y)/(m*b:ℕ):ℤ):Bit) = r
      generalize (((i*((m:ℤ)*p)-(a:ℤ)*y-v-1)/(a*((m*b:ℕ):ℤ)):ℤ):Bit) = s
      linear_combination (r-s) * two
    · simp
  intro s
  change (∑ i ∈ range (L+L), ∑ y ∈ range (m*b), f y*E (s+i) y) = 0
  rw [sum_range_add, ← sum_add_distrib]
  have rearrange (i : ℕ) : s + (L+i) = s+i+L := by omega
  simp_rw [rearrange,← sum_add_distrib,pair]
  rw [sum_comm,step]
  have hg (y : ℕ) : gate K b y < b := Nat.mod_lt _ hb
  simp_rw [residueCount hb (hg _)]
  rw [← mul_sum, ← sum_mul, mass per]
  have h : (M:Bit)*b=0 := by
    rw [mul_comm, ← Nat.cast_mul, ← step]
    obtain ⟨t,ht⟩ := he
    rw [ht, Nat.cast_add, ← two_mul, two, zero_mul]
  rw [← mul_assoc,← mul_assoc,h,zero_mul,zero_mul]

lemma limits {L B q F V m : ℕ} (hl : 0<L) (he : Even L) (hq : 0<q) (hV : 0<V)
    (hf : L*F/V=L*B/q) (lt : 2*B<m*q) : 2*F<m*V := by
  obtain ⟨k,hk⟩ := he
  have hk' : 0<k := by omega
  have h : L*B/q < k*m := by
    rw [Nat.div_lt_iff_lt_mul hq, hk, show (k+k)*B=k*(2*B) by ring,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left lt hk'
  rw [← hf, Nat.div_lt_iff_lt_mul hV,hk, show (k+k)*F=k*(2*F) by ring,Nat.mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_left h

lemma endpoint {m L b B F : ℕ} (bd : b ∣ L) (pos : B ≡ F [MOD m*L+m*L]) :
    ∃ t : ℤ, (F:ℤ) = B+((m*b:ℕ):ℤ)*(2*t) := by
  have mb : m*b ∣ m*L := by obtain ⟨d,hd⟩ := bd; exact ⟨d,by rw [hd,mul_assoc]⟩
  simpa only [Nat.cast_one,one_mul] using shift (show 1*(m*b) ∣ m*L by simpa using mb) pos

theorem first_prefix {q V B L m : ℕ} (hm : 0<m) (hl : 0<L) (he : Even L) (hq : 0<q)
    (long : (m*L+m*L)*L<V) (cong : q ≡ V [MOD m*L+m*L]) (lt : 2*B<m*q) :
    ∃ F, 2*F<m*V ∧ B ≡ F [MOD m*L+m*L] ∧ L*B/q=L*F/V ∧
    ∀ f : ℕ → Bit, Period m f → ∀ a b K : ℕ, 0<a → 0<b → a*b ∣ L →
      value f (m*b) K V a F = value f (m*b) K q a B := by
  have hr : 0<m*L+m*L := by positivity
  have hV : 0<V := by omega
  obtain ⟨F,pos,hf,_⟩ := realise hr hl long B (L*B/q)
  refine ⟨F,limits hl he hq hV hf lt,pos,hf.symm,?_⟩
  intro f per a b K ha hb hab
  have bd := dvd_trans (dvd_mul_left b a) hab
  obtain ⟨t,ht⟩ := endpoint bd pos
  obtain ⟨d,hd⟩ := hab
  have mb : m*b ∣ m*L := ⟨a*d,by rw [hd]; ring⟩
  have hw := Nat.mul_pos hm hb
  have pw : Period (m*b) f := fun x y h => per x y (h.of_dvd (dvd_mul_right _ _))
  obtain ⟨u,hp⟩ := shift (show a*(m*b) ∣ m*L from ⟨d,by rw [hd]; ring⟩) cong
  have hd' : L = a*(b*d) := by rw [hd,Nat.mul_assoc]
  have hbd : 0<b*d := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hd'; omega)
  have top : 1*a*B/q=1*a*F/V := by
    rw [← height hbd hd' 1, ← height hbd hd' 1, mul_one, hf]
  have e (x : ℕ) (hx : 0<x) (y : ℕ) :
      value f (m*b) K x a y = base f (m*b) K y +
        stairs true (row f a (m*b) (m*b) K ((x:ℤ)-1) y) 1 (1*a*y/x) := by
    simpa using decompose (B:=y) ha hw hw (dvd_refl _) pw (by decide : 0<1) hx K
      ((x:ℤ)-1) false (by simp [sign])
  rw [e V hV,e q hq,top]
  unfold base
  rw [align (base_cancel hw mb per he K) pos]
  have move : (V:ℤ)-1 = (q:ℤ)-1+(a:ℤ)*((m*b:ℕ):ℤ)*(2*u) := by rw [hp]; ring
  rw [move,ht]
  rw [show row f a (m*b) (m*b) K ((q:ℤ)-1+a*((m*b:ℕ):ℤ)*(2*u)) (B+((m*b:ℕ):ℤ)*(2*t)) =
              row f a (m*b) (m*b) K ((q:ℤ)-1) B from
            funext fun v => row_change ha hw f K _ _ v u t]

#print axioms first_prefix

theorem second_prefix {q V c C B L p P m : ℕ} (hm : 0<m)
    (hl : 0<L) (he : Even L) (hc : 0<c) (hq : 0<q)
    (big : L*(L+L) ≤ C) (long : (m*L+m*L)*(L*C)<V)
    (neg : Bool) (rel : (q:ℤ) = c*(m*(p:ℤ))+sign neg) (rel' : (V:ℤ) = C*(m*(P:ℤ))+sign neg)
    (step : c ≡ C [MOD L+L]) (prime : p ≡ P [MOD L+L])
    (lt : 2*B<m*q) :
    ∃ F, 2*F<m*V ∧ B ≡ F [MOD m*L+m*L] ∧ L*B/q=L*F/V ∧
    ∀ f : ℕ → Bit, Period m f → ∀ a b K : ℕ, 0<a → 0<b → a*b ∣ L →
      value f b K V (C*a) F = value f b K q (c*a) B := by
  have hr : 0<L+L := by omega
  have hC := lt_of_lt_of_le (Nat.mul_pos hl hr) big
  have hV : 0<V := by omega
  obtain ⟨F,pos,hf,hu⟩ := matching_cell hl hr (by positivity : 0<m*L+m*L) big long (L*B/q) (L*c*B/q) B
  have half := limits hl he hq hV hf lt
  refine ⟨F,half,pos,hf.symm,?_⟩
  intro f per a b K ha hb hab
  obtain ⟨u,hp⟩ := shift hab prime
  have bd := dvd_trans (dvd_mul_left b a) hab
  obtain ⟨t,ht⟩ := endpoint bd pos
  obtain ⟨M,hlm⟩ := bd
  obtain ⟨d,hd⟩ := hab
  have hd' : L = a*(b*d) := by rw [hd,Nat.mul_assoc]
  have hbd : 0<b*d := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hd'; omega)
  have sub : b*d*(L+L) ∣ L*(L+L) := ⟨a,by rw [hd']; ring⟩
  have top := shrink hbd (hu.of_dvd sub)
  rw [height hbd hd', height hbd hd'] at top
  have same : c*a*B/q/c=C*a*F/V/C := by
    rw [← height hbd hd' c, ← height hbd hd' C, Nat.div_div_eq_div_mul,
      Nat.mul_comm (b*d) c, ← Nat.div_div_eq_div_mul, coarse hc,
      Nat.div_div_eq_div_mul (L*C*F/V), Nat.mul_comm (b*d) C, ← Nat.div_div_eq_div_mul (L*C*F/V) C (b*d), coarse hC,hf]
  have hw := Nat.mul_pos hm hb
  have bw : b ∣ m*b := dvd_mul_left _ _
  have pw : Period (m*b) f := fun x y h => per x y (h.of_dvd (dvd_mul_right _ _))
  have mb : b ∣ m*L := ⟨m*M,by rw [hlm]; ring⟩
  rw [decompose ha hb hw bw pw hC hV K _ neg rel', decompose ha hb hw bw pw hc hq K _ neg rel]
  unfold base
  rw [align (base_cancel hb mb per he K) pos]
  have move : (m:ℤ)*P = (m:ℤ)*p+(a:ℤ)*((m*b:ℕ):ℤ)*(2*u) := by rw [hp]; push_cast; ring
  rw [move,ht]
  rw [show row f a b (m*b) K ((m:ℤ)*p+a*((m*b:ℕ):ℤ)*(2*u)) (B+((m*b:ℕ):ℤ)*(2*t)) =
              row f a b (m*b) K ((m:ℤ)*p) B from
            funext fun v => row_change ha hw f K _ _ v u t]
  exact congrArg (_ + ·) (stair_transport (row_cancel ha hb hm per hlm hd he K p B)
    hc hC step top same (!neg)).symm

#print axioms second_prefix

-- The -1 bit counts allowed positions except multiples of the modulus.
def negBit (f : ℕ → Bit) (q B : ℕ) :=
  pre (fun i => f (i+1)) B - pre (fun i => f (q*(i+1))) (B/q)

lemma negBit_eq {m L B F q V : ℕ} {f : ℕ → Bit} (per : Period m f)
    (hl : 0<L) (he : Even L) (pos : B ≡ F [MOD m*L+m*L])
    (co : L*B/q=L*F/V) (cong : q ≡ V [MOD m*L+m*L]) :
    negBit f q B = negBit f V F := by
  have can : Cancels (m*L+m*L) (fun i => f (i+1)) := by
    intro s
    simp_rw [show ∀ i, s+i+1=s+1+i by intro i; omega]
    rw [← Nat.mul_add,zero_mass per (he.add he)]
  have ht : B/q=F/V := by
    simpa only [mul_one,one_mul] using
      (show 1*1*B/q=1*1*F/V by
        rw [← height hl (one_mul L).symm 1,← height hl (one_mul L).symm 1,mul_one,co])
  have eq : (fun i => f (q*(i+1))) = (fun i => f (V*(i+1))) := by
    funext i
    exact per _ _ ((cong.of_dvd (dvd_add (dvd_mul_right m L) (dvd_mul_right m L))).mul_right _)
  unfold negBit
  rw [align can pos,ht,eq]

-- K and J are the normalized lift parameters for the two prefixes.
structure Test where
  a : ℕ
  b : ℕ
  K : ℕ
  J : ℕ

def raw (f : ℕ → Bit) (m q c A B : ℕ) (t : Test) :=
  value f (m*t.b) t.K q t.a A + value f t.b t.J q (c*t.a) B

def Fits (f : ℕ → Bit) (m q c A B : ℕ) (bias : Test) (tests : List Test)
    (target : Test → Bit) (minus : Bit) : Prop :=
  negBit f q A + negBit f q B = minus ∧
  ∀ t ∈ tests, raw f m q c A B t + raw f m q c A B bias = target t

-- The certificate premise only involves the finite box at the auxiliary modulus V.
theorem exclude {q V m c C L p P : ℕ} {neg : Bool}
    (hm : 0<m) (hl : 0<L) (he : Even L) (hc : 0<c) (hq : 0<q)
    (big : L*(L+L) ≤ C) (long : (m*L+m*L)*(L*C)<V)
    (rel : (q:ℤ) = c*(m*(p:ℤ))+sign neg) (rel' : (V:ℤ) = C*(m*(P:ℤ))+sign neg)
    (step : c ≡ C [MOD L+L]) (prime : p ≡ P [MOD L+L]) (cong : q ≡ V [MOD m*L+m*L])
    {f : ℕ → Bit} (per : Period m f) (bias : Test) (tests : List Test)
    (target : Test → Bit) (minus : Bit)
    (ok : ∀ t ∈ bias::tests, 0<t.a ∧ 0<t.b ∧ t.a*t.b ∣ L)
    (cert : ∀ X Y, 2*X<m*V → 2*Y<m*V → ¬ Fits f m V C X Y bias tests target minus) :
    ∀ A B, 2*A<m*q → 2*B<m*q → ¬ Fits f m q c A B bias tests target minus := by
  intro A B ha hb h
  have hc' := lt_of_lt_of_le (Nat.mul_pos hl (by omega : 0<L+L)) big
  have less := lt_of_le_of_lt (Nat.mul_le_mul_left (m*L+m*L) (Nat.le_mul_of_pos_right L hc')) long
  obtain ⟨X,hx,px,ex,fx⟩ := first_prefix hm hl he hq less cong ha
  obtain ⟨Y,hy,py,ey,fy⟩ := second_prefix hm hl he hc hq big long neg rel rel' step prime hb
  have eq (t : Test) (ht : t ∈ bias::tests) : raw f m V C X Y t = raw f m q c A B t := by
    obtain ⟨a,b,d⟩ := ok t ht
    unfold raw
    rw [fx f per _ _ _ a b d,fy f per _ _ _ a b d]
  apply cert X Y hx hy
  constructor
  · rw [← negBit_eq per hl he px ex cong,← negBit_eq per hl he py ey cong]
    exact h.1
  · intro t ht
    rw [eq t (List.mem_cons_of_mem _ ht),eq bias (by simp)]
    exact h.2 t ht

#print axioms exclude
end FirstPrimes.Bands.Filtered
