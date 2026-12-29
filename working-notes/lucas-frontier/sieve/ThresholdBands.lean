import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
The two prefix transport statements in transport.md, §§3–4.
Start at simultaneous and first_prefix. The normalized floor summand is
defined in floors. Both endpoints work for all eligible fractions at once.
No primality or arithmetic sign comparison is proved in this file.
-/
namespace FirstPrimes.Bands
open Finset
abbrev Bit := ZMod 2

def pre (f : ℕ → Bit) (n : ℕ) := ∑ i ∈ range n, f i
def Cancels (R : ℕ) (f : ℕ → Bit) :=
  ∀ s, (∑ i ∈ range R, f (s+i)) = 0

theorem foldPre {R : ℕ} {f : ℕ → Bit} (hf : Cancels R f) (n : ℕ) :
    pre f n = pre f (n%R) := by
  have add (b t : ℕ) : pre f (b+R*t) = pre f b := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      unfold pre
      rw [sum_range_add f (b+R*t), hf, add_zero]
      exact ih
  simpa only [Nat.mod_add_div] using add (n%R) (n/R)

theorem align {R : ℕ} {f : ℕ → Bit} (hf : Cancels R f)
    {n m : ℕ} (h : n ≡ m [MOD R]) : pre f n = pre f m := by
  rw [foldPre hf n, foldPre hf m, show n%R = m%R from h]

theorem alignPoint {R : ℕ} {f : ℕ → Bit} (hf : Cancels R f)
    {n m : ℕ} (h : n ≡ m [MOD R]) : f n = f m := by
  have hs := align hf (h.add_right 1)
  unfold pre at hs
  rw [sum_range_succ, sum_range_succ] at hs
  exact add_left_cancel ((congrArg (· + f n) (align hf h)).symm.trans hs)

-- A piecewise constant row index with spacing c.
def band (f : ℕ → ℕ → Bit) (c n : ℕ) := pre (fun i => f (i/c) i) n

lemma splitBand (f : ℕ → ℕ → Bit) (c n d : ℕ)
    (_hc : 0 < c) (l : d*c ≤ n) (u : n ≤ (d+1)*c) :
    band f c n = band f c (d*c) + (pre (f d) n - pre (f d) (d*c)) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le l
  subst n
  unfold band pre
  rw [sum_range_add, sum_range_add (f d), add_sub_cancel_left]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro i hi
  have hi' := mem_range.mp hi
  have he : (d*c+i)/c = d := by
    apply Nat.div_eq_of_lt_le
    · omega
    · omega
  rw [he]

theorem band_transport {R c C n N : ℕ} {f : ℕ → ℕ → Bit}
    (hf : ∀ v, Cancels R (f v))
    (hc : 0 < c) (hC : 0 < C) (step : c ≡ C [MOD R]) (top : n ≡ N [MOD R])
    (same : n/c = N/C) : band f c n = band f C N := by
  have grid (d : ℕ) : band f c (d*c) = band f C (d*C) := by
    induction d with
    | zero => simp [band,pre]
    | succ d ih =>
      rw [splitBand f c ((d+1)*c) d hc (by rw [Nat.succ_mul]; omega) le_rfl,
          splitBand f C ((d+1)*C) d hC (by rw [Nat.succ_mul]; omega) le_rfl,
          ih, align (hf d) (step.mul_left (d+1)), align (hf d) (step.mul_left d)]
  let d := n/c
  have dl (b a : ℕ) (h : d = b/a) (ha : 0 < a) : d*a ≤ b ∧ b ≤ (d+1)*a := by
    rw [h]
    exact ⟨Nat.div_mul_le_self b a, (by rw [Nat.succ_mul]; exact (Nat.lt_div_mul_add ha).le)⟩
  obtain ⟨l,u⟩ := dl n c rfl hc
  obtain ⟨L,U⟩ := dl N C same hC
  rw [splitBand f c n d hc l u, splitBand f C N d hC L U,
      grid d, align (hf d) top, align (hf d) (step.mul_left d)]

lemma residueCount {b x : ℕ} (hb : 0 < b) (hx : x < b) (M s : ℕ) (z : Bit) :
    (∑ i ∈ range (b*M), if (s+i)%b = x then z else 0) = M*z := by
  have one (t : ℕ) : (∑ i ∈ range b, if (t+i)%b=x then z else 0) = z := by
    let j := (x+b-t%b)%b
    have hj : j < b := Nat.mod_lt _ hb
    have good : (t+j)%b=x := by
      unfold j
      rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
      have : t%b+(x+b-t%b) = x+b := by have := Nat.mod_lt t hb; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    rw [sum_eq_single_of_mem j (mem_range.mpr hj), if_pos good]
    intro i hi hij
    refine if_neg fun gi => hij ?_
    have he : t+i ≡ t+j [MOD b] := gi.trans good.symm
    exact (Nat.ModEq.add_left_cancel (Nat.ModEq.refl t) he).eq_of_lt_of_lt (mem_range.mp hi) hj
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [← Nat.add_assoc, one]
    push_cast
    ring

-- A row at a fixed value v of the perturbation. sel y is the unique residue
-- modulo b of eligible heights, not necessarily distinct for different y.
def entry (a b : ℕ) (p v : ℤ) (sel : ℕ → ℕ) (top : ℕ → ℤ) (y i : ℕ) : Bit :=
  if i%b = sel y then
    ((top y - ((i*p - (a:ℤ)*y + v) / ((a:ℤ)*b)) : ℤ) : Bit)
  else 0

def row (a b : ℕ) (p v : ℤ) (sel : ℕ → ℕ) (top : ℕ → ℤ) (i : ℕ) : Bit :=
  ∑ y ∈ range b, entry a b p v sel top y i

theorem row_cancel {a b L M d : ℕ} (ha : 0<a) (hb : 0<b) (hm : L=b*M)
    (hd : L=a*b*d) (he : Even L) (p v : ℤ) (sel : ℕ → ℕ) (top : ℕ → ℤ)
    (hs : ∀ y, sel y < b) : Cancels (L+L) (row a b p v sel top) := by
  have hab : (a:ℤ)*b ≠ 0 := by positivity
  have two : (2:Bit) = 0 := by decide
  have step (i y : ℕ) :
      entry a b p v sel top y i + entry a b p v sel top y (i+L) =
      if i%b = sel y then -((d:Bit)*(p:Bit)) else 0 := by
    have mo : (i+L)%b = i%b := by rw [hm, Nat.mul_comm, Nat.add_mul_mod_self_right]
    unfold entry
    rw [mo]
    split
    · have h : ((i:ℤ)+L)*p - (a:ℤ)*y + v =
          (i*p - (a:ℤ)*y + v) + ((a:ℤ)*b)*(d*p) := by rw [hd]; push_cast; ring
      rw [Nat.cast_add, h, Int.add_mul_ediv_left _ _ hab]
      push_cast
      linear_combination ((top y:Bit)-(((i*p - (a:ℤ)*y + v) / ((a:ℤ)*b) : ℤ):Bit)) * two
    · simp
  intro s
  rw [sum_range_add, ← sum_add_distrib]
  have rearrange (i : ℕ) : s + (L+i) = s+i+L := by omega
  simp_rw [rearrange,row,← sum_add_distrib,step]
  rw [sum_comm, hm]
  simp_rw [residueCount hb (hs _)]
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, ← hm]
  obtain ⟨u,hu⟩ := he
  rw [hu, Nat.cast_add, ← two_mul, two, zero_mul, zero_mul]

-- Heights 1 through n have different conventions at the exact multiples of c.
def stairs (neg : Bool) (f : ℤ → ℕ → Bit) (c n : ℕ) :=
  ∑ i ∈ range n, f (if neg then -((i:ℤ)/c)-1 else ((i:ℤ)+1)/c) (i+1)

theorem stair_transport {R c C n N : ℕ} {f : ℤ → ℕ → Bit}
    (hf : ∀ v, Cancels R (f v))
    (hc : 0 < c) (hC : 0 < C) (step : c ≡ C [MOD R]) (top : n ≡ N [MOD R])
    (same : n/c = N/C) (neg : Bool) :
    stairs neg f c n = stairs neg f C N := by
  cases neg with
  | true =>
    let g := fun (v i : ℕ) => f (-(v:ℤ)-1) (i+1)
    have hg (v : ℕ) : Cancels R (g v) := by
      intro s
      convert hf (-(v:ℤ)-1) (s+1) using 1
      unfold g
      exact sum_congr rfl fun i _ => by rw [show s+i+1=s+1+i by omega]
    have E (a m : ℕ) : stairs true f a m = band g a m := by
      simp [stairs,band,pre,g,Int.natCast_ediv]
    rw [E,E]
    exact band_transport hg hc hC step top same
  | false =>
    let g := fun (v : ℕ) => f v
    have E (a m : ℕ) : stairs false f a m + f 0 0 = band g a m + g (m/a) m := by
      unfold band pre
      rw [← sum_range_succ (fun i => g (i/a) i), sum_range_succ']
      simp [stairs,g,Int.natCast_ediv]
    apply add_right_cancel (b := f 0 0)
    rw [E,E,band_transport (f:=g) (fun v => hf v) hc hC step top same,
        same]
    exact congrArg (_ + ·) (alignPoint (hf (N/C : ℕ)) top)

theorem row_change {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p B v : ℤ)
    (sel : ℕ → ℕ) (u t : ℤ) :
    row a b (p+(a:ℤ)*b*(2*u)) v sel (fun y => (B+b*(2*t)-y)/b) =
    row a b p v sel (fun y => (B-y)/b) := by
  have ab : (a:ℤ)*b ≠ 0 := by positivity
  have bb : (b:ℤ) ≠ 0 := by positivity
  funext i
  apply sum_congr rfl
  intro y _
  unfold entry
  split
  · dsimp only
    rw [show B+b*(2*t)-y = B-(y:ℤ)+b*(2*t) by ring,
      Int.add_mul_ediv_left _ _ bb,
      show (i:ℤ) * (p + (a:ℤ)*b*(2*u)) - a*y + v =
       (i*p-(a:ℤ)*y+v) + (a:ℤ)*b*(2*(u*i)) by ring, Int.add_mul_ediv_left _ _ ab]
    push_cast
    rw [show (2:Bit)=0 by decide]
    ring
  · rfl

def excess (neg : Bool) (a b c n : ℕ) (p B : ℤ) (sel : ℕ → ℕ) :=
  stairs neg (fun v => row a b p v sel (fun y => (B-y)/b)) c n

theorem excess_transport {a b L M d c C n N : ℕ} (ha : 0<a) (hb : 0<b)
    (hm : L=b*M) (hd : L=a*b*d) (he : Even L)
    (p B : ℤ) (sel : ℕ → ℕ) (hs : ∀ y, sel y < b)
    (hc : 0 < c) (hC : 0 < C) (step : c ≡ C [MOD L+L])
    (top : n ≡ N [MOD L+L]) (same : n/c = N/C) (neg : Bool) (u t : ℤ) :
    excess neg a b C N (p+(a:ℤ)*b*(2*u)) (B+b*(2*t)) sel =
    excess neg a b c n p B sel := by
  unfold excess
  simp_rw [row_change ha hb]
  exact (stair_transport (fun v => row_cancel ha hb hm hd he p v sel _ hs)
      hc hC step top same neg).symm

def gate (K b y : ℕ) := (b - K*y%b)%b

lemma zero_gate {b : ℕ} (hb : 0 < b) (x j : ℕ) :
    (x+j)%b = 0 ↔ j%b = (b-x%b)%b := by
  have good : (x+(b-x%b))%b=0 := by
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.mod_lt x hb).le, Nat.mod_self]
  constructor
  · intro h
    have he : x+j ≡ x+(b-x%b) [MOD b] := h.trans good.symm
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl x) he
  · intro h
    have he : x+j ≡ x+(b-x%b) [MOD b] := Nat.ModEq.add_left x h
    exact Eq.trans he good

lemma jump {b : ℕ} (hb : 0<b) (z : ℤ) :
    z/b - (z-1)/b = if z%(b:ℤ)=0 then 1 else 0 := by
  have bp : 0 < (b:ℤ) := by exact_mod_cast hb
  have r := Int.emod_nonneg z bp.ne'
  have l := Int.emod_lt_of_pos z bp
  have E := Int.mul_ediv_add_emod z b
  split
  · rename_i h
    have e : (z-1)/(b:ℤ) = z/b-1 := by
      apply le_antisymm
      · rw [← Int.lt_add_one_iff, sub_add_cancel, Int.ediv_lt_iff_lt_mul bp, mul_comm]
        omega
      · rw [Int.le_ediv_iff_mul_le bp, sub_mul, one_mul, mul_comm]
        omega
    omega
  · rename_i h
    have e : (z-1)/(b:ℤ) = z/b := by
      apply le_antisymm
      · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul bp, add_mul, one_mul, mul_comm]; omega
      · rw [Int.le_ediv_iff_mul_le bp, mul_comm]
        omega
    omega

lemma hits {b y : ℕ} (hb : 0 < b) (hy : y < b) (j : ℕ) :
    ((j:ℤ)-y)/(b:ℤ) - (j-y-1)/(b:ℤ) =
      if j%b=y then 1 else 0 := by
  rw [jump hb]
  have e : ((j:ℤ)-y)%(b:ℤ)=0 ↔ j%b=y := by
    rw [← Int.dvd_iff_emod_eq_zero, ← Int.modEq_iff_dvd, Int.ModEq,
        ← Int.natCast_emod, ← Int.natCast_emod, Int.natCast_inj, Nat.mod_eq_of_lt hy, eq_comm]
  simp only [e]

lemma above {b y t B : ℕ} (hb : 0 < b) (hy : y < b) (ht : t ≤ B) :
    (∑ j ∈ range B, if t < j+1 ∧ (j+1)%b=y then (1:Bit) else 0) =
      ((((B:ℤ)-y)/b - ((t:ℤ)-y)/b : ℤ) : Bit) := by
  induction B, ht using Nat.le_induction with
  | base =>
    rw [sub_self, Int.cast_zero]
    exact sum_eq_zero fun j hj => if_neg (by have := mem_range.mp hj; omega)
  | succ B h ih =>
    simp only [sum_range_succ, ih, and_iff_right (by omega : t < B+1)]
    have e := congrArg (Int.cast (R:=Bit)) (hits hb hy (B+1))
    rw [apply_ite (Int.cast (R:=Bit)), Int.cast_one, Int.cast_zero] at e
    rw [← e, ← Int.cast_add]
    push_cast
    rw [show (B:ℤ)+1-y-1=B-y by ring]
    ring

lemma moveFloor {b : ℕ} (hb : 0 < b) (x n : ℕ) :
    ((((x+n)/b:ℕ):Bit)) =
    ((x/b:ℕ):Bit) + ∑ i ∈ range n, if (x+(i+1))%b=0 then (1:Bit) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc (G:=Bit), ← ih]
    have e := jump hb (x+(n:ℤ)+1)
    rw [add_sub_cancel_right, show (x:ℤ)+n+1 = ((x+(n+1):ℕ):ℤ) by push_cast; ring,
      ← Int.natCast_ediv, ← Int.natCast_emod, ← Nat.cast_add, ← Int.natCast_ediv] at e
    have h := congrArg (Int.cast (R:=Bit)) e
    simp only [Int.cast_sub,Int.cast_natCast,Int.natCast_eq_zero, apply_ite (Int.cast (R:=Bit)),
      Int.cast_zero,Int.cast_one] at h
    exact sub_eq_iff_eq_add'.mp h

def baseSum (b K B : ℕ) := pre (fun i => ((K*(i+1)/b:ℕ):Bit)) B
def floors (b K q D B : ℕ) :=
  ∑ j ∈ range B, (((K*(j+1)+D*(j+1)/q)/b:ℕ):Bit)

-- Count vertical crossings first and then reorder the rectangle.
theorem swap {b D q B : ℕ} (hb : 0<b) (hd : 0<D) (hq : 0<q) (K : ℕ)
    (strict : ∀ j < B, ∀ i : ℕ, (i+1)*q ≠ D*(j+1)) :
    floors b K q D B = baseSum b K B +
      ∑ i ∈ range (D*B/q), ∑ y ∈ range b, if (i+1)%b = gate K b y then
        ((((B:ℤ)-y)/b - (((((i+1)*q/D:ℕ):ℤ)-y)/b) : ℤ) : Bit) else 0 := by
  let I := D*B/q
  let rect (j i y : ℕ) := if (i+1)%b=gate K b y then
    (if (i+1)*q/D < j+1 ∧ (j+1)%b=y then (1:Bit) else 0) else 0
  have col (j : ℕ) (hj : j ∈ range B) :
      (∑ i ∈ range (D*(j+1)/q), if (K*(j+1)+(i+1))%b=0 then (1:Bit) else 0) =
      ∑ i ∈ range I, ∑ y ∈ range b, rect j i y := by
    have le : D*(j+1)/q ≤ I :=
      Nat.div_le_div_right (Nat.mul_le_mul_left D (mem_range.mp hj))
    have cell (i : ℕ) : (∑ y ∈ range b,rect j i y) =
        if i < D*(j+1)/q then (if (K*(j+1)+(i+1))%b=0 then (1:Bit) else 0) else 0 := by
      rw [sum_eq_single_of_mem ((j+1)%b) (mem_range.mpr (Nat.mod_lt _ hb))]
      · have eq : (i+1)*q/D < j+1 ↔ i < D*(j+1)/q := by
          rw [Nat.div_lt_iff_lt_mul hd, ← Nat.add_one_le_iff (n:=i), Nat.le_div_iff_mul_le hq,
            Nat.mul_comm (j+1)]
          have := strict j (mem_range.mp hj) i
          omega
        have eg : gate K b ((j+1)%b) = gate K b (j+1) := by
          unfold gate
          rw [Nat.mul_mod_mod]
        simp only [rect,eg,eq, and_true]
        simp only [zero_gate hb,gate]
        split_ifs <;> rfl
      · intro y _ hy
        simp [rect,Ne.symm hy]
    simp_rw [cell]
    conv_rhs => rw [← sum_filter]
    have h : (range I).filter (fun i => i < D*(j+1)/q) = range (D*(j+1)/q) := by
      ext i; simp only [mem_filter, mem_range]; omega
    rw [h]
  unfold floors
  simp_rw [moveFloor hb]
  rw [sum_add_distrib]
  apply congrArg (_ + ·)
  rw [sum_congr rfl col, sum_comm]
  apply sum_congr rfl
  intro i hi
  have le : (i+1)*q/D ≤ B := by
    have hh := (Nat.le_div_iff_mul_le hq).mp (show i+1 ≤ D*B/q from mem_range.mp hi)
    exact (Nat.div_le_div_right hh).trans (by rw [Nat.mul_div_cancel_left _ hd])
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  by_cases e : (i+1)%b = gate K b y
  · simp only [rect,e, if_true]
    exact above hb (mem_range.mp hy) le
  · simp [rect,e]

def sign (neg : Bool) : ℤ := if neg then -1 else 1

lemma signed_floor (neg : Bool) {c : ℕ} (hc : 0 < c) (i : ℕ) :
    ((i:ℤ)+1)*sign neg / c =
    (if neg then -((i:ℤ)/c)-1 else ((i:ℤ)+1)/c) := by
  cases neg with
  | false => simp [sign]
  | true =>
    simp only [sign,if_true,mul_neg_one]
    have hp : (0:ℤ)<c := by exact_mod_cast hc
    have := Int.mul_ediv_add_emod (i:ℤ) c
    have := Int.emod_nonneg (i:ℤ) hp.ne'
    have := Int.emod_lt_of_pos (i:ℤ) hp
    apply le_antisymm
    · rw [← Int.lt_add_one_iff, sub_add_cancel, Int.ediv_lt_iff_lt_mul hp, neg_mul, mul_comm]
      omega
    · rw [Int.le_ediv_iff_mul_le hp, sub_mul, one_mul, neg_mul, mul_comm]
      omega

lemma bottom {q c a b : ℕ} (ha : 0<a) (hc : 0<c) (p : ℤ) (neg : Bool)
    (hq : (q:ℤ) = c*p+sign neg) (i y : ℕ) :
    (((((i+1)*q/(c*a):ℕ):ℤ)-y)/b) =
    (((i:ℤ)+1)*p-a*y+(if neg then -((i:ℤ)/c)-1 else ((i:ℤ)+1)/c))/(a*b) := by
  have cp : (0:ℤ)<c := by exact_mod_cast hc
  have ap : (0:ℤ)<a := by exact_mod_cast ha
  have sub (x:ℤ) : x/a - (y:ℤ) = (x-(a:ℤ)*y)/a := by
    rw [Int.sub_ediv_of_dvd _ (dvd_mul_right (a:ℤ) (y:ℤ)), Int.mul_ediv_cancel_left _ ap.ne']
  rw [Int.natCast_ediv, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hq,
      ← Int.ediv_ediv cp.le,
      show ((i:ℤ)+1)*(c*p+sign neg) = ((i:ℤ)+1)*sign neg + c*(((i:ℤ)+1)*p) by ring,
      Int.add_mul_ediv_left _ _ cp.ne', signed_floor neg hc,
      sub,
      Int.ediv_ediv ap.le]
  congr 2
  ring

lemma decompose {q c a b B : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hq : 0<q)
    (K : ℕ) (p : ℤ) (neg : Bool) (rel : (q:ℤ) = c*p+sign neg)
    (strict : ∀ j < B, ∀ i : ℕ, (i+1)*q ≠ c*a*(j+1)) :
    floors b K q (c*a) B = baseSum b K B +
      excess neg a b c (c*a*B/q) p B (gate K b) := by
  rw [swap hb (Nat.mul_pos hc ha) hq K strict]
  unfold excess stairs row entry
  simp_rw [bottom ha hc p neg rel]
  simp only [Nat.cast_add, Nat.cast_one]

lemma base_cancel {b L M : ℕ} (hb : 0<b) (hm : L=b*M) (he : Even L) (K : ℕ) :
    Cancels (L+L) (fun i => ((K*(i+1)/b:ℕ):Bit)) := by
  intro s
  rw [sum_range_add, ← sum_add_distrib]
  have two : (2:Bit) = 0 := by decide
  have h (i : ℕ) : K*(s+(L+i)+1) = K*(s+i+1)+b*(K*M) := by rw [hm]; ring
  simp_rw [h, Nat.add_mul_div_left _ _ hb, Nat.cast_add, ← add_assoc, ← two_mul, two,
    zero_mul, zero_add]
  rcases he with ⟨t,ht⟩
  rw [sum_const,card_range,nsmul_eq_mul,ht,Nat.cast_add, ← two_mul, two, zero_mul, zero_mul]
theorem floors_move {q Q c C a b B F L M d : ℕ} (ha : 0<a) (hb : 0<b)
    (hm : L=b*M) (hd : L=a*b*d) (he : Even L)
    (hc : 0<c) (hC : 0<C) (hq : 0<q) (hQ : 0<Q)
    (K : ℕ) (p P : ℤ) (neg : Bool)
    (rel : (q:ℤ) = c*p+sign neg) (rel' : (Q:ℤ) = C*P+sign neg)
    (strict : ∀ j < B, ∀ i : ℕ, (i+1)*q ≠ c*a*(j+1))
    (strict' : ∀ j < F, ∀ i : ℕ, (i+1)*Q ≠ C*a*(j+1))
    (step : c ≡ C [MOD L+L]) (pos : B ≡ F [MOD L+L])
    (top : c*a*B/q ≡ C*a*F/Q [MOD L+L]) (same : c*a*B/q/c = C*a*F/Q/C)
    (u t : ℤ) (hp : P = p+(a:ℤ)*b*(2*u)) (ht : (F:ℤ) = B+b*(2*t)) :
    floors b K Q (C*a) F = floors b K q (c*a) B := by
  rw [decompose ha hb hC hQ K P neg rel' strict', decompose ha hb hc hq K p neg rel strict]
  unfold baseSum
  rw [align (base_cancel hb hm he K) pos, hp, ht]
  exact congrArg (_ + ·) (excess_transport ha hb hm hd he p B (gate K b)
    (fun y => Nat.mod_lt _ hb) hc hC step top same neg u t)

#print axioms floors_move

-- Put a specified residue in an arbitrary full interval of integers.
lemma pick {R : ℕ} (hr : 0<R) (x lo : ℕ) :
    ∃ z, lo ≤ z ∧ z < lo + R ∧ x ≡ z [MOD R] := by
  let t := x+R-lo%R
  refine ⟨lo + t%R, Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hr) _, ?_⟩
  change x%R = (lo+t%R)%R
  have h : lo%R + t = x+R := by
    have := Nat.mod_lt lo hr
    unfold t
    omega
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod, h, Nat.add_mod_right]

lemma realise {R V D : ℕ} (hr : 0<R) (hd : 0<D) (long : R*D<V) (x u : ℕ) :
    ∃ z, x ≡ z [MOD R] ∧ D*z/V=u ∧ D*z < (u+1)*V := by
  obtain ⟨z,hz,ht,hx⟩ := pick hr x (u*V/D+1)
  have hv : 0<V := by omega
  have hi : D*z < (u+1)*V := by
    have h := Nat.mul_le_mul_right D (show z ≤ u*V/D+R by omega)
    rw [Nat.add_mul] at h
    have := Nat.div_mul_le_self (u*V) D
    rw [Nat.mul_comm D z,Nat.succ_mul]
    omega
  have hl : u*V ≤ D*z := by
    have h := Nat.mul_le_mul_right D hz
    rw [Nat.succ_mul] at h
    rw [Nat.mul_comm D z]
    have := Nat.lt_div_mul_add (a:=u*V) hd
    omega
  exact ⟨z,hx,le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hv).mpr hi))
    ((Nat.le_div_iff_mul_le hv).mpr hl),hi⟩

lemma shrink {x y d R : ℕ} (hd : 0<d) (h : x ≡ y [MOD d*R]) :
    x/d ≡ y/d [MOD R] := by
  have f (z : ℕ) : z/d%R = z%(d*R)/d%R := by
    conv_lhs => rw [← Nat.mod_add_div z (d*R), Nat.mul_assoc, Nat.add_mul_div_left _ _ hd,
      Nat.add_mul_mod_self_left]
  change x/d%R = y/d%R
  rw [f x,f y, show x%(d*R)=y%(d*R) from h]

lemma height {L a d : ℕ} (hd : 0<d) (hl : L=a*d) (c B q : ℕ) :
    L*c*B/q/d=c*a*B/q := by
  rw [Nat.div_div_eq_div_mul,hl, show a*d*c*B=d*(c*a*B) by ring, Nat.mul_comm q d,
    Nat.mul_div_mul_left _ _ hd]

lemma coarse {c : ℕ} (hc : 0<c) (L B q : ℕ) : L*c*B/q/c = L*B/q := by
  rw [Nat.div_div_eq_div_mul, show L*c*B=c*(L*B) by ring, Nat.mul_comm q c,
    Nat.mul_div_mul_left _ _ hc]

-- The period W for the endpoint may include an extra coprimality filter.
theorem matching_cell {L R W C V : ℕ} (hl : 0<L) (hr : 0<R) (hw : 0<W)
    (big : L*R ≤ C) (long : W*(L*C)<V) (x u B : ℕ) :
    ∃ F, B ≡ F [MOD W] ∧ L*F/V=x ∧ u ≡ L*C*F/V [MOD L*R] := by
  have hp := Nat.mul_pos hl hr
  have hc := lt_of_lt_of_le hp big
  obtain ⟨v,hv,ht,hu⟩ := pick hp u (x*C)
  obtain ⟨F,hf,hv',_⟩ := realise hw (Nat.mul_pos hl hc) long B v
  refine ⟨F,hf,?_,hv'.symm ▸ hu⟩
  rw [← coarse hc L F V, hv']
  apply le_antisymm _ ((Nat.le_div_iff_mul_le hc).mpr hv)
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hc, Nat.succ_mul]
  omega

lemma shift {L a b x y : ℕ} (h : a*b ∣ L) (eq : x ≡ y [MOD L+L]) :
    ∃ u : ℤ, (y:ℤ) = x+(a:ℤ)*b*(2*u) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp eq
  refine ⟨d*z,?_⟩
  rw [hd] at hz
  push_cast at hz
  linear_combination hz

#print axioms matching_cell

lemma no_tie {q D B : ℕ} (h : q.Coprime D) (lt : B < q) :
    ∀ j < B, ∀ i : ℕ, (i+1)*q ≠ D*(j+1) := by
  intro j hj i hi
  have h1 : q ∣ D*(j+1) := hi ▸ dvd_mul_left q (i+1)
  have := Nat.le_of_dvd (Nat.succ_pos j) (h.dvd_of_dvd_mul_left h1)
  omega

lemma half_cell {L B q F V : ℕ} (hl : 0<L) (he : Even L) (hq : 0<q) (hV : 0<V)
    (hf : L*F/V=L*B/q) (lt : 2*B<q) : 2*F<V := by
  obtain ⟨k,hk⟩ := he
  have hk' : 0<k := by omega
  have h : L*B/q < k := by
    rw [Nat.div_lt_iff_lt_mul hq, hk, show (k+k)*B=k*(2*B) by ring]
    exact Nat.mul_lt_mul_of_pos_left lt hk'
  rw [← hf, Nat.div_lt_iff_lt_mul hV,hk, show (k+k)*F=k*(2*F) by ring] at h
  exact Nat.lt_of_mul_lt_mul_left h

-- A single new endpoint transports every fraction with ab dividing L.
theorem simultaneous {q V c C B L p P : ℕ}
    (hl : 0<L) (he : Even L) (hc : 0<c) (hq : 0<q)
    (big : L*(L+L) ≤ C) (long : (L+L)*(L*C)<V)
    (neg : Bool) (rel : (q:ℤ) = c*(p:ℤ)+sign neg) (rel' : (V:ℤ) = C*(P:ℤ)+sign neg)
    (step : c ≡ C [MOD L+L]) (prime : p ≡ P [MOD L+L])
    (lt : 2*B<q) :
    ∃ F, 2*F<V ∧ B ≡ F [MOD L+L] ∧ L*B/q=L*F/V ∧
    ∀ a b K : ℕ, 0<a → 0<b → a*b ∣ L → q.Coprime (c*a) → V.Coprime (C*a) →
      floors b K V (C*a) F = floors b K q (c*a) B := by
  have hr : 0<L+L := by omega
  have hC := lt_of_lt_of_le (Nat.mul_pos hl hr) big
  have hV : 0<V := by omega
  obtain ⟨F,pos,hf,hu⟩ := matching_cell hl hr hr big long (L*B/q) (L*c*B/q) B
  have half := half_cell hl he hq hV hf lt
  refine ⟨F,half,pos,hf.symm,?_⟩
  intro a b K ha hb hab co co'
  obtain ⟨u,hp⟩ := shift hab prime
  have bd := dvd_trans (dvd_mul_left b a) hab
  obtain ⟨t,ht⟩ := shift (show 1*b ∣ L by simpa using bd) pos
  simp only [Nat.cast_one,one_mul] at ht
  obtain ⟨M,hm⟩ := bd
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
  exact floors_move ha hb hm hd he hc hC hq hV K p P neg rel rel'
    (no_tie co (by omega)) (no_tie co' (by omega)) step pos top same u t hp ht

#print axioms simultaneous

-- For the unshifted prefix we may take c=C=1, p=q-1 and P=V-1.
theorem first_prefix {q V B L : ℕ} (hl : 0<L) (he : Even L) (hq : 0<q)
    (long : (L+L)*L<V) (cong : q ≡ V [MOD L+L]) (lt : 2*B<q) :
    ∃ F, 2*F<V ∧ B ≡ F [MOD L+L] ∧ L*B/q=L*F/V ∧
    ∀ a b K : ℕ, 0<a → 0<b → a*b ∣ L → q.Coprime a → V.Coprime a →
      floors b K V a F = floors b K q a B := by
  have hr : 0<L+L := by omega
  have hV : 0<V := by omega
  obtain ⟨F,pos,hf,_⟩ := realise hr hl long B (L*B/q)
  have half := half_cell hl he hq hV hf lt
  refine ⟨F,half,pos,hf.symm,?_⟩
  intro a b K ha hb hab co co'
  obtain ⟨u,hp⟩ := shift hab cong
  have bd := dvd_trans (dvd_mul_left b a) hab
  obtain ⟨t,ht⟩ := shift (show 1*b ∣ L by simpa using bd) pos
  simp only [Nat.cast_one,one_mul] at ht
  obtain ⟨M,hm⟩ := bd
  obtain ⟨d,hd⟩ := hab
  have hd' : L = a*(b*d) := by rw [hd,Nat.mul_assoc]
  have hbd : 0<b*d := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hd'; omega)
  have top : 1*a*B/q=1*a*F/V := by
    rw [← height hbd hd' 1, ← height hbd hd' 1, mul_one, hf]
  have h := floors_move ha hb hm hd he (by decide : 0<(1:ℕ)) (by decide : 0<(1:ℕ))
    hq hV K ((q:ℤ)-1) ((V:ℤ)-1) false (by simp [sign]) (by simp [sign])
    (no_tie (by simpa using co) (by omega)) (no_tie (by simpa using co') (by omega))
    (Nat.ModEq.refl 1) (B:=B) (F:=F) pos (by rw [top]) (by rw [top])
    u t (by rw [hp]; ring) ht
  simpa using h

#print axioms first_prefix
end FirstPrimes.Bands
