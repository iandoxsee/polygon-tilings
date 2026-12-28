import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Algebra of the finite path supplement. The grid proof checks the
pair moments and endpoint regrouping separately. The identification
of the boundary sums with Dedekind sums and arithmetic specialization
of the grid parameters still require the paper argument. The path
statement assumes the edge formula (C). -/
namespace FirstPrimes.FinitePath
open Finset

def jump (x y z a b c : ℚ) :=
  (x+a)*(y+b)*(z+c) - (x-a)*(y-b)*(z-c)

theorem cubic (x y z a b c : ℚ) :
    jump x y z a b c = 2*a*(y*z)+2*b*(z*x)+2*c*(x*y)+2*a*b*c := by
  unfold jump
  ring

/-- The endpoint products give the same total when regrouped by
grid boundary. The step σ wraps the final boundary to the first. -/
theorem regroup {ι : Type} [Fintype ι] (σ : Equiv.Perm ι)
    (U V W A B C i j k : ι → ℚ) (a b c : ℚ)
    (up : ∀ x, U x + a = A (σ x) + i (σ x)/2)
    (um : ∀ x, U x - a = A x - i x/2)
    (vp : ∀ x, V x + b = B (σ x) + j (σ x)/2)
    (vm : ∀ x, V x - b = B x - j x/2)
    (wp : ∀ x, W x + c = C (σ x) + k (σ x)/2)
    (wm : ∀ x, W x - c = C x - k x/2) :
    ∑ x, jump (U x) (V x) (W x) a b c =
      ∑ x, jump (A x) (B x) (C x) (i x/2) (j x/2) (k x/2) := by
  simp only [jump,up,um,vp,vm,wp,wm,sum_sub_distrib]
  rw [Equiv.sum_comp σ (fun x => (A x+i x/2)*(B x+j x/2)*(C x+k x/2))]

/-- The samples of U_s on one slice of the CRT decomposition. -/
def sample (m R k j : ℕ) : ℚ :=
  ((k : ℚ)+1/2+m*(j : ℚ))/((m : ℚ)*R)-1/2

private theorem twice_sum (n : ℕ) :
    2*(∑ j ∈ range n, (j : ℚ)) = (n : ℚ)*(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linear_combination ih

theorem slice (m R k : ℕ) (hm : 0 < m) (hr : 0 < R) :
    (∑ j ∈ range R, sample m R k j) = (2*(k : ℚ)+1-m)/(2*m) := by
  have em : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have er : (R : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [sample,div_eq_mul_inv,sum_sub_distrib,← sum_mul,
    sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  field_simp
  linear_combination (m : ℚ)*twice_sum R

private theorem squares (n m : ℕ) :
    3*(∑ k ∈ range n, (2*(k : ℚ)+1-m)^2) =
      (n : ℚ)*(4*(n : ℚ)^2-6*n*m+3*(m : ℚ)^2-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linear_combination ih

/-- Pair moment assuming the enumeration of each CRT slice. -/
theorem moment {ι : Type} [Fintype ι] (V W : ι → ℚ)
    (m R T : ℕ) (r g : ℚ) (hm : 0 < m) (hr : 0 < R) (ht : 0 < T)
    (fac : (m : ℚ) = r*g)
    (crt : (∑ x, V x*W x) = g*∑ k ∈ range m, (∑ i ∈ range R, sample m R k i) *
      (∑ j ∈ range T, sample m T k j)) :
    12*r*(∑ x, V x*W x) = (m : ℚ)^2-1 := by
  have em : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [crt,← mul_assoc, mul_assoc 12 r g,← fac]
  simp_rw [fun k => slice m R k hm hr,fun k => slice m T k hm ht,← sq,div_pow]
  simp only [div_eq_mul_inv,← sum_mul]
  field_simp
  linear_combination 4*squares m m

private theorem blocks (n m : ℕ) (f : ℕ → ℚ) :
    (∑ i ∈ range (n*m), f i) =
      ∑ j ∈ range n, ∑ k ∈ range m, f (j*m+k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

private theorem residues (n : ℕ) [NeZero n] (f : ℕ → ℚ) :
    (∑ x : ZMod n, f x.val) = ∑ i ∈ range n, f i := by
  refine sum_bij (fun a _ => a.val) (fun a _ => mem_range.mpr a.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective n h) ?_ (by intros; rfl)
  intro i hi
  exact ⟨(i : ZMod n),mem_univ _,by dsimp; rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi)]⟩

theorem crt_product (R T : ℕ) [NeZero R] [NeZero T] (h : R.Coprime T)
    (f g : ℕ → ℚ) :
    (∑ x ∈ range (R*T), f (x%R)*g (x%T)) =
      (∑ i ∈ range R, f i)*(∑ j ∈ range T, g j) := by
  rw [← residues (R*T) (fun i => f (i%R)*g (i%T)),← residues R f,← residues T g]
  have he : (∑ x : ZMod (R*T), f (x.val%R)*g (x.val%T)) =
      ∑ y : ZMod R × ZMod T, f y.1.val*g y.2.val := by
    refine Fintype.sum_equiv (ZMod.chineseRemainder h).toEquiv _ _ ?_
    intro x
    have hc : (ZMod.chineseRemainder h) x = (↑x.val,↑x.val) := by
      have t := map_natCast (ZMod.chineseRemainder h) x.val
      rw [ZMod.natCast_zmod_val] at t
      exact t
    change _ = f ((ZMod.chineseRemainder h x).1.val)*g ((ZMod.chineseRemainder h x).2.val)
    rw [hc]
    simp only [ZMod.val_natCast]
  rw [he,Fintype.sum_prod_type]
  simp only [← mul_sum,← sum_mul]

def grid (m R j : ℕ) := sample m R (j%m) ((j/m)%R)

/-- Midpoint product on a grid of g blocks with coprime period ratios. -/
theorem grid_pair (m R T g : ℕ) [NeZero R] [NeZero T] (hm : 0 < m)
    (h : R.Coprime T) :
    (∑ j ∈ range (g*(R*T)*m), grid m R j * grid m T j) =
      g*∑ k ∈ range m, (∑ i ∈ range R, sample m R k i) *
        (∑ l ∈ range T, sample m T k l) := by
  rw [blocks (g*(R*T)) m, sum_comm, mul_sum]
  refine sum_congr rfl ?_
  intro k hk
  have hk' := mem_range.mp hk
  have hh (i : ℕ) (N : ℕ) : grid m N (i*m+k) = sample m N k (i%N) := by
    unfold grid
    rw [add_comm (i*m),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hk',
        Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt hk',zero_add]
  simp_rw [hh]
  rw [blocks g (R*T),← crt_product R T h]
  have hi (x i : ℕ) (N : ℕ) (hn : N ∣ R*T) : (x*(R*T)+i)%N = i%N := by
    rw [add_comm, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hn x),
      add_zero,Nat.mod_mod]
  simp_rw [fun x i => hi x i R (dvd_mul_right _ _),fun x i => hi x i T (dvd_mul_left _ _)]
  rw [sum_const,card_range,nsmul_eq_mul]

/-- The midpoint formula in terms of a positive period n. -/
def mid (n j : ℕ) : ℚ := ((j%n : ℕ) + (1:ℚ)/2)/n-1/2

theorem grid_eq (m R j : ℕ) (hm : 0 < m) (hr : 0 < R) :
    mid (m*R) j = grid m R j := by
  have h : (j%m)+m*((j/m)%R) < m*R := by
    have h1 := Nat.mod_lt j hm
    have h2 := Nat.mul_le_mul_left m (Nat.mod_lt (j/m) hr)
    rw [Nat.mul_succ] at h2
    omega
  have e : j%(m*R) = (j%m)+m*((j/m)%R) := by
    have h1 := Nat.div_add_mod j m
    have h2 := congrArg (fun t => m*t) (Nat.div_add_mod (j/m) R)
    dsimp at h2
    rw [mul_add,← mul_assoc] at h2
    have he : (j%m)+m*((j/m)%R)+m*R*(j/m/R) = j := by omega
    exact (congrArg (fun t => t%(m*R)) he.symm).trans (by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h])
  unfold mid grid sample
  rw [e]
  push_cast
  ring

/-- Complete pair moment. For the supplement use m = r*g,
R = t/g, T = s/g and M = r*s*t. -/
theorem midpoint_moment (m R T g M : ℕ) [NeZero R] [NeZero T] (r : ℚ)
    (hm : 0 < m) (h : R.Coprime T) (fac : (m : ℚ) = r*g)
    (size : M = g*(R*T)*m) :
    12*r*(∑ j : Fin M, mid (m*R) j.val * mid (m*T) j.val) = (m : ℚ)^2-1 := by
  apply moment (fun j : Fin M => mid (m*R) j.val) (fun j => mid (m*T) j.val)
    m R T r g hm (NeZero.pos R) (NeZero.pos T) fac
  simp_rw [fun j => grid_eq m R j hm (NeZero.pos R),fun j => grid_eq m T j hm (NeZero.pos T)]
  rw [Fin.sum_univ_eq_sum_range (fun j => grid m R j*grid m T j),size]
  exact grid_pair m R T g hm h

def saw (n j : ℕ) : ℚ := if j%n = 0 then 0 else ((j%n : ℕ):ℚ)/n-1/2

def hit (n j : ℕ) : ℚ := if j%n = 0 then 1 else 0

theorem left (n j : ℕ) :
    mid n j - 1/(2*n) = saw n j - hit n j/2 := by
  unfold mid saw hit
  by_cases h : j%n = 0
  · rw [if_pos h,if_pos h,h]
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · rw [if_neg h,if_neg h]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem right (n j : ℕ) (hn : 0 < n) :
    mid n j + 1/(2*n) = saw n (j+1) + hit n (j+1)/2 := by
  have en : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold mid saw hit
  have he : (j+1)%n = (j%n+1)%n := by rw [Nat.mod_add_mod]
  have h := Nat.mod_lt j hn
  by_cases h' : j%n+1 = n
  · rw [he,h',Nat.mod_self,if_pos rfl,if_pos rfl]
    have eq := congrArg (fun x : ℕ => (x:ℚ)) h'
    push_cast at eq
    field_simp
    linarith
  · rw [he,Nat.mod_eq_of_lt (by omega : j%n+1 < n),if_neg (by omega),if_neg (by omega)]
    push_cast
    field_simp
    ring

theorem wrap (n M : ℕ) [NeZero M] (hn : 0 < n) (hd : n ∣ M) (j : Fin M) :
    mid n j.val + 1/(2*n) = saw n (j+1).val + hit n (j+1).val/2 := by
  rw [right n _ hn]
  unfold saw hit
  have he : (j+1).val%n = (j.val+1)%n := by
    rw [Fin.val_add,show (1 : Fin M).val = 1%M by rfl,Nat.add_mod_mod,Nat.mod_mod_of_dvd _ hd]
  rw [he]

/-- The jump identity on the actual cyclic grid at three divisor periods. -/
theorem grid_regroup (a b c M : ℕ) [NeZero M]
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (da : a ∣ M) (db : b ∣ M) (dc : c ∣ M) :
    (∑ x : Fin M, jump (mid a x.val) (mid b x.val) (mid c x.val)
      (1/(2*a)) (1/(2*b)) (1/(2*c))) =
      ∑ x : Fin M, jump (saw a x.val) (saw b x.val) (saw c x.val)
        (hit a x.val/2) (hit b x.val/2) (hit c x.val/2) := by
  exact regroup (Equiv.addRight (1:Fin M))
    (fun x => mid a x.val) (fun x => mid b x.val) (fun x => mid c x.val)
    (fun x => saw a x.val) (fun x => saw b x.val) (fun x => saw c x.val)
    (fun x => hit a x.val) (fun x => hit b x.val) (fun x => hit c x.val)
    (1/(2*a)) (1/(2*b)) (1/(2*c))
    (wrap a M ha da) (fun x => left a x.val)
    (wrap b M hb db) (fun x => left b x.val)
    (wrap c M hc dc) (fun x => left c x.val)

/-- Interior and endpoint evaluations of a cubic difference yield
formula (B), conditional on the pair averages and regrouping. -/
theorem reciprocity {ι : Type} [Fintype ι]
    (U V W A B C i j k : ι → ℚ) (r s t M p q w : ℚ)
    (size : (Fintype.card ι : ℚ) = M) (level : r*s*t = M) (nz : M ≠ 0)
    (pU : 12*r*(∑ x, V x*W x) = p-1)
    (pV : 12*s*(∑ x, W x*U x) = q-1)
    (pW : 12*t*(∑ x, U x*V x) = w-1)
    (total : ∑ x, jump (U x) (V x) (W x) (r/(2*M)) (s/(2*M)) (t/(2*M)) =
      ∑ x, jump (A x) (B x) (C x) (i x/2) (j x/2) (k x/2)) :
    12*M*((∑ x, i x*(B x*C x)) + (∑ x, j x*(C x*A x)) +
      (∑ x, k x*(A x*B x)) + (∑ x, i x*j x*k x)/4) = p+q+w := by
  have h (x : ι) : jump (A x) (B x) (C x) (i x/2) (j x/2) (k x/2) =
      i x*(B x*C x)+j x*(C x*A x)+k x*(A x*B x)+(1/4)*(i x*j x*k x) := by
    rw [cubic]
    ring
  simp only [h] at total
  simp only [cubic,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,size] at total
  rw [show (∑ x, i x*j x*k x)/4 = (1/4)*(∑ x, i x*j x*k x) by ring, ← total]
  field_simp
  ring_nf
  linear_combination 4*M*pU + 4*M*pV + 4*M*pW + 12*level

/-- Subtract v² times the level-one equation to get (C).
Both hypotheses use the residue permutations from the manuscript. -/
theorem edge (v c d gc gd X Y x y D : ℚ)
    (hv : 12*D = -3*v + v^2/(c*d) + d/c*gc^2 + c/d*gd^2 - 12*v*(X-Y))
    (h1 : (0 : ℚ) = -3 + 1/(c*d) + d/c + c/d - 12*(x-y)) :
    12*D = 12*v*(Y-v*y) - 12*v*(X-v*x) + 3*v*(v-1) +
      d/c*(gc^2-v^2) + c/d*(gd^2-v^2) := by
  simp only [div_eq_mul_inv] at *
  linear_combination hv - v^2*h1

/-- Telescoping of (C) for an arbitrary number of path edges.
D j is the contribution between positive denominators j+1 and j+2.
The initial edge has zero contribution. -/
theorem path (F c e b D : ℕ → ℚ) (v : ℚ) (n : ℕ)
    (nonzero : ∀ i < n, c (i+1) ≠ 0) (beg : F 1 = 0) (zero : c 0 = 0)
    (adj : ∀ i < n, c i + c (i+2) = b i*c (i+1))
    (edge : ∀ i < n, 12*D i = F (i+2) - F (i+1) + 3*v*(v-1) +
      c (i+2)/c (i+1)*e (i+1) + c (i+1)/c (i+2)*e (i+2)) :
    12*(∑ i ∈ range n, D i) = F (n+1) + 3*v*(v-1)*n +
      (∑ i ∈ range n, b i*e (i+1)) + c n/c (n+1)*e (n+1) := by
  induction n with
  | zero => simp [beg, zero]
  | succ n ih =>
    specialize ih (fun i hi => nonzero i (by omega))
      (fun i hi => adj i (by omega)) (fun i hi => edge i (by omega))
    have h : c n / c (n+1) + c (n+2) / c (n+1) = b n := by
      rw [← add_div,adj n (by omega),mul_div_cancel_right₀ _ (nonzero n (by omega))]
    rw [sum_range_succ,sum_range_succ,mul_add,ih,edge n (by omega),Nat.cast_succ]
    linear_combination e (n+1)*h

end FirstPrimes.FinitePath
