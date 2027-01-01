import Std
/-! Exact order of a Boolean difference test. No period assumption in the forward direction. -/
namespace DifferenceOrder

abbrev Word := Nat → Bool

def diff (s : Nat) (f : Word) : Word := fun x => f x ^^ f (x+s)

def diffPow : Nat → Word → Word
  | 0, f => f
  | n+1, f => diff 1 (diffPow n f)

def Exact (d : Nat) (f : Word) : Prop := ∀ x, diffPow d f x = true

theorem commute (s t : Nat) (f : Word) : diff s (diff t f) = diff t (diff s f) := by
  funext x
  simp only [diff, Nat.add_right_comm x s t]
  generalize f x = a
  generalize f (x+s) = b
  generalize f (x+t) = c
  generalize f (x+t+s) = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem power_commute (n s : Nat) (f : Word) :
    diffPow n (diff s f) = diff s (diffPow n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [diffPow, ih, commute, diffPow]

theorem add (n m : Nat) (f : Word) :
    diffPow (n+m) f = diffPow n (diffPow m f) := by
  induction n with
  | zero => simp [diffPow]
  | succ n ih => rw [Nat.succ_add, diffPow, ih, diffPow]

theorem twice (s : Nat) (f : Word) : diff s (diff s f) = diff (s+s) f := by
  funext x
  simp only [diff, Nat.add_assoc]
  generalize f x = a
  generalize f (x+s) = b
  generalize f (x+(s+s)) = c
  cases a <;> cases b <;> cases c <;> rfl

theorem dyadic (k : Nat) (f : Word) : diffPow (2^k) f = diff (2^k) f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ,Nat.mul_two,add,ih,ih,twice]

def Period (p : Nat) (f : Word) : Prop := ∀ x, f (x+p) = f x

theorem flip {f : Word} {s : Nat} (h : ∀ x, diff s f x = true) (x : Nat) :
    f (x+s) = !f x := by
  have e := h x
  unfold diff at e
  cases a : f x <;> cases b : f (x+s) <;> simp_all

theorem odd_step {s : Nat} {f : Word} (h : ∀ x, diff s f x = true) (j : Nat) :
    ∀ x, diff (s*(2*j+1)) f x = true := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    intro x
    have he : s*(2*(j+1)+1) = s*(2*j+1)+s+s := by
      rw [show 2*(j+1)+1=2*j+1+1+1 by omega, Nat.mul_succ,Nat.mul_succ]
    unfold diff
    rw [he,← Nat.add_assoc,← Nat.add_assoc,flip h,flip h,Bool.not_not]
    exact ih x

theorem period_mul {p : Nat} {f : Word} (h : Period p f) (j : Nat) :
    Period (p*j) f := by
  induction j with
  | zero => simp [Period]
  | succ j ih =>
    intro x
    rw [Nat.mul_succ,← Nat.add_assoc,h,ih]

theorem period_diff {p : Nat} {f : Word} (h : Period p f) (s : Nat) :
    Period p (diff s f) := by
  intro x
  unfold diff
  rw [Nat.add_right_comm x p s,h,h]

theorem period_pow {p : Nat} {f : Word} (h : Period p f) (n : Nat) :
    Period p (diffPow n f) := by
  induction n with
  | zero => exact h
  | succ n ih => exact period_diff ih 1

theorem odd_inv (j k : Nat) :
    ∃ a b : Nat, (2*j+1)*(2*a+1) = 1+2^k*b := by
  induction k with
  | zero => exact ⟨0,2*j,by simp [Nat.add_comm]⟩
  | succ k ih =>
    obtain ⟨a,b,h⟩ := ih
    by_cases he : b%2=0
    · refine ⟨a,b/2,?_⟩
      rw [h, Nat.pow_succ, Nat.mul_assoc, show 2*(b/2)=b by omega]
    · by_cases hk : k=0
      · simp [hk, Nat.mul_add, Nat.mul_comm _ (2*a)] at h
        grind
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      refine ⟨a+2^l,b/2+j+1,?_⟩
      rw [show 2*(a+2^l)+1=2*a+1+2^(l+1) by rw [Nat.pow_succ];omega,
        Nat.mul_add (2*j+1) (2*a+1), h,Nat.pow_succ _ (l+1)]
      rw [Nat.add_assoc, Nat.mul_comm (2*j+1), ← Nat.mul_add,Nat.mul_assoc]
      congr 2
      omega

theorem undo_odd {k : Nat} {f : Word} (hp : Period (2^k) f) (s j : Nat)
    (h : ∀ x, diff (s*(2*j+1)) f x = true) : ∀ x, diff s f x = true := by
  obtain ⟨a,b,hab⟩ := odd_inv j k
  intro x
  have he := odd_step h a x
  rw [Nat.mul_assoc,hab,Nat.mul_add,Nat.mul_one, Nat.mul_left_comm s (2^k)] at he
  unfold diff at he
  rw [← Nat.add_assoc,period_mul hp (s*b)] at he
  exact he

structure Shift where
  k : Nat
  j : Nat

def weight (a : Shift) := 2^a.k
def step (a : Shift) := weight a * (2*a.j+1)

def total : List Shift → Nat
  | [] => 0
  | a::as => weight a + total as

def score : List Shift → Word → Word
  | [], f => f
  | a::as, f => score as (diff (step a) f)

theorem consume (n : Nat) (a : Shift) (f : Word)
    (h : Exact (weight a + n) f) : Exact n (diff (step a) f) := by
  unfold Exact at *
  rw [add,weight,dyadic] at h
  rw [power_commute]
  exact odd_step h a.j

theorem detect (as : List Shift) (f : Word) (h : Exact (total as) f) :
    ∀ x, score as f x = true := by
  induction as generalizing f with
  | nil => exact h
  | cons a as ih => exact ih _ (consume _ a f h)

theorem necessary (as : List Shift) {f : Word} {k : Nat}
    (hp : Period (2^k) f) (h : ∀ x, score as f x = true) : Exact (total as) f := by
  induction as generalizing f with
  | nil => exact h
  | cons a as ih =>
    have hh := ih (period_diff hp (step a)) h
    unfold Exact at *
    rw [power_commute] at hh
    rw [total,add,weight,dyadic]
    exact undo_odd (period_pow hp _) _ a.j hh

theorem half_turn (as : List Shift) (f : Word) (k : Nat) (ht : total as = 2^k)
    (h : ∀ x, f (x+2^k) = !f x) : ∀ x, score as f x = true := by
  apply detect
  unfold Exact
  rw [ht,dyadic]
  intro x
  simp only [diff,h]
  cases f x <;> rfl

def combine : List Word → Word
  | [] => fun _ => false
  | f::fs => fun x => f x ^^ combine fs x

theorem score_xor (as : List Shift) (f g : Word) (x : Nat) :
    score as (fun i => f i ^^ g i) x = (score as f x ^^ score as g x) := by
  induction as generalizing f g with
  | nil => rfl
  | cons a as ih =>
    have h : diff (step a) (fun i => f i ^^ g i) =
        (fun i => diff (step a) f i ^^ diff (step a) g i) := by
      funext i
      simp only [diff]
      generalize f i = u
      generalize f (i+step a) = v
      generalize g i = w
      generalize g (i+step a) = z
      cases u <;> cases v <;> cases w <;> cases z <;> rfl
    simp only [score, h, ih]

theorem score_zero (as : List Shift) (x : Nat) :
    score as (fun _ => false) x = false := by
  induction as with
  | nil => rfl
  | cons a as ih => exact ih

theorem some_row (as : List Shift) (fs : List Word) (x : Nat)
    (h : score as (combine fs) x = true) :
    ∃ f ∈ fs, score as f x = true := by
  induction fs with
  | nil => simp [combine,score_zero] at h
  | cons f fs ih =>
    rw [combine,score_xor] at h
    cases e : score as f x with
    | true => exact ⟨f,by simp,e⟩
    | false =>
      simp [e] at h
      obtain ⟨g,hg,he⟩ := ih h
      exact ⟨g,by simp [hg],he⟩

theorem detect_batch (as : List Shift) (fs : List Word)
    (h : Exact (total as) (combine fs)) (x : Nat) :
    ∃ f ∈ fs, score as f x = true :=
  some_row as fs x (detect as _ h x)

theorem half_period {f : Word} (n k : Nat) (hn : n < 2^k) (h : Exact n f) :
    Period (2^k) f := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ 2^k by omega)
  have hz : diffPow (n+1) f = fun _ => false := by
    funext x
    unfold Exact at h
    simp [diffPow,diff,h]
  have he : diff (2^k) f = fun _ => false := by
    rw [← dyadic,hu,Nat.add_comm,add,hz]
    clear hu
    induction u with
    | zero => rfl
    | succ u ih => rw [diffPow,ih]; rfl
  intro x
  have hx := congrFun he x
  unfold diff at hx
  cases e : f x <;> cases g : f (x+2^k) <;> simp_all


def integral (f : Word) : Nat → Bool
  | 0 => false
  | n+1 => integral f n ^^ f n

theorem integral_ok (f : Word) : diff 1 (integral f) = f := by
  funext x
  simp only [diff, integral]
  cases f x <;> cases integral f x <;> rfl

def pascal : Nat → Word
  | 0 => fun _ => true
  | n+1 => integral (pascal n)

theorem exact_pascal (n : Nat) : Exact n (pascal n) := by
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    change ∀ x, diffPow (n+1) (integral (pascal n)) x = true
    rw [add]
    change ∀ x, diffPow n (diff 1 (integral (pascal n))) x = true
    rw [integral_ok]
    exact ih

theorem pascal_correct (as : List Shift) (k : Nat) (h : total as < 2^k) :
    Period (2^k) (pascal (total as)) ∧
    ∀ x, score as (pascal (total as)) x = true :=
  ⟨half_period _ _ h (exact_pascal _),detect _ _ (exact_pascal _)⟩

def Reaches (t s : Nat) := ∃ a b : Nat, s*a = t+(3*t)*b

theorem inject_step {t s : Nat} {f : Word} (hm : Period (3*t) f)
    (hr : Reaches t s) (ht : ¬Period t f) : ¬Period t (diff s f) := by
  intro h
  have hs : Period s (diff t f) := by
    intro x
    have hc := congrFun (commute s t f) x
    change (diff t f x ^^ diff t f (x+s)) = (diff s f x ^^ diff s f (x+t)) at hc
    rw [h] at hc
    cases a : diff t f x <;> cases b : diff t f (x+s) <;> simp_all
  obtain ⟨a,b,hab⟩ := hr
  have hta : Period t (diff t f) := by
    intro x
    have he := period_mul hs a x
    rw [hab,← Nat.add_assoc,period_mul (period_diff hm _) b] at he
    exact he
  apply ht
  intro x
  have ee := hta (x+t)
  simp only [diff] at ee
  rw [show x+t+t+t=x+3*t by omega,hm] at ee
  cases e : f (x+t+t) <;> cases g : f x <;> cases a : f (x+t) <;> simp_all

abbrev Grid := Nat → Nat → Bool

def gridDiff (z : Nat × Nat) (F : Grid) : Grid :=
  fun x y => F x y ^^ F (x+z.1) (y+z.2)

def run : List (Nat × Nat) → Grid → Grid
  | [], F => F
  | z::zs, F => run zs (gridDiff z F)

def block (as : List Shift) (F : Grid) : Grid :=
  fun x y => score as (fun a => F a y) x

theorem block_ok (as : List Shift) (F : Grid) :
    run (as.map (fun a => (step a,0))) F = block as F := by
  induction as generalizing F with
  | nil => rfl
  | cons a as ih => rw [List.map_cons,run,ih]; rfl

theorem survives {f : Word} {t : Nat} (hm : Period (3*t) f) (ht : ¬ Period t f)
    (zs : List (Nat × Nat)) (hz : ∀ z ∈ zs, Reaches t z.2) :
    ∃ g : Word, (¬ Period t g) ∧ run zs (fun _ => f) = (fun _ => g) := by
  induction zs generalizing f with
  | nil => exact ⟨f,ht,rfl⟩
  | cons a zs ih =>
    exact ih (period_diff hm a.2) (inject_step hm (hz a (by simp)) ht)
      (fun z h => hz z (List.mem_cons_of_mem a h))

theorem mixed (as : List Shift) {t : Nat} (g : Word) (hm : Period (3*t) g)
    (ht : ¬ Period t g) (zs : List (Nat × Nat)) (hz : ∀ z ∈ zs, Reaches t z.2) :
    let F : Grid := fun x y => pascal (total as) x && g y
    ∃ y, ∀ x, run zs (run (as.map (fun a => (step a,0))) F) x y = true := by
  intro F
  have he : run (as.map (fun a => (step a,0))) F = (fun _ => g) := by
    rw [block_ok]
    funext x y
    change score as (fun a => pascal (total as) a && g y) x = g y
    cases e : g y
    · simp [score_zero]
    · simpa using detect as _ (exact_pascal _) x
  obtain ⟨u,hu,hr⟩ := survives hm ht zs hz
  rw [he,hr]
  apply Classical.byContradiction
  intro h
  apply hu
  intro a
  have hh (y : Nat) : u y = false := by
    cases w : u y
    · rfl
    · exact False.elim (h ⟨y,fun _ => w⟩)
  rw [hh,hh]

#print axioms detect_batch
#print axioms necessary
#print axioms half_turn
#print axioms pascal_correct
#print axioms mixed

end DifferenceOrder
