import Std

/-! An explicit reflection test for an arbitrary list of nonzero shifts. -/
namespace ReachableSupport

abbrev Word := Int → Bool

def balanced (d : Int) (f : Word) := ∀ x, (f x ^^ f (x+d)) = f (x+2*d)
def shiftDiff (a : Int) (f : Word) : Word := fun x => f x ^^ f (x+a)
def asym (f : Word) := ∀ j : Int, ∃ x, f x ≠ f (j-x)
def generates (d a : Int) := ∃ (n : Nat) (t : Int), (n:Int)*a = d+t*(3*d)

theorem balanced.period {d : Int} {f : Word} (h : balanced d f) (x : Int) :
    f (x+3*d) = f x := by
  have e := h (x+d)
  rw [show x+d+d = x+2*d by omega, show x+d+2*d=x+3*d by omega, ← h] at e
  rw [← e]
  cases f x <;> cases f (x+d) <;> decide

theorem balanced.cycles {d : Int} {f : Word} (h : balanced d f) (x t : Int) :
    f (x+t*(3*d)) = f x := by
  have pos (n : Nat) (z : Int) : f (z+(n:Int)*(3*d)) = f z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc, h.period, ih]
  cases t with
  | ofNat n => exact pos n x
  | negSucc n =>
    have e := pos (n+1) (x+Int.negSucc n*(3*d))
    rw [show Int.negSucc n = -((↑(n+1):Int)) by omega, Int.neg_mul] at e ⊢
    rw [show x + -(↑(n+1)*(3*d)) + ↑(n+1)*(3*d) = x by omega] at e
    exact e.symm

theorem inject {d a : Int} (ha : generates d a) (f : Word)
    (h : balanced d f) (e : ∀ x, f x = f (x+a)) (x : Int) : f x = false := by
  have it (n : Nat) (y : Int) : f y = f (y+(n:Int)*a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc, ← e]
      exact ih
  obtain ⟨n,t,hn⟩ := ha
  have step (y : Int) : f y = f (y+d) := by
    have s := it n y
    rw [hn, ← Int.add_assoc, h.cycles] at s
    exact s
  have b := h x
  rw [show x+2*d=x+d+d by omega, ← step, ← step, Bool.xor_self] at b
  exact (step x).trans b.symm

private theorem combine (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) =
    ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem balanced.diff {d : Int} {f : Word} (h : balanced d f) (a : Int) :
    balanced d (shiftDiff a f) := by
  intro x
  unfold shiftDiff
  rw [combine, h, show x+d+a=x+a+d by omega, h, show x+2*d+a=x+a+2*d by omega]

private theorem xoreq {a b : Bool} : (a ^^ b) = false ↔ a = b := by cases a <;> cases b <;> decide

theorem asym.diff {d a : Int} {f : Word} (h : balanced d f)
    (u : asym f) (ha : generates d a) : asym (shiftDiff a f) := by
  intro j
  apply Classical.byContradiction
  intro bad
  have eq (x : Int) : shiftDiff a f x = shiftDiff a f (j-x) :=
    Classical.byContradiction fun he => bad ⟨x,he⟩
  let w : Word := fun x => f x ^^ f (j+a-x)
  have hw : balanced d w := by
    intro x
    unfold w
    rw [combine, h]
    let y := j+a-(x+2*d)
    have q := h y
    rw [show y+d=j+a-(x+d) by unfold y; omega, show y+2*d=j+a-x by unfold y; omega] at q
    rw [← q, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have ew (x : Int) : w x = w (x+a) := by
    have q := eq x
    unfold shiftDiff at q
    unfold w
    rw [show j+a-(x+a)=j-x by omega, show j+a-x=j-x+a by omega]
    rw [← xoreq, combine, q, Bool.xor_comm (f (j-x+a)), Bool.xor_self]
  obtain ⟨x,hx⟩ := u (j+a)
  exact hx (xoreq.mp (inject ha w hw ew x))

def applyList : List Int → Word → Word
  | [], f => f
  | a::l, f => applyList l (shiftDiff a f)

theorem arbitrary {d : Int} (l : List Int) (hl : ∀ a ∈ l, generates d a)
    {f : Word} (h : balanced d f) (u : asym f) :
    balanced d (applyList l f) ∧ asym (applyList l f) := by
  induction l generalizing f with
  | nil => exact ⟨h,u⟩
  | cons a l ih =>
    exact ih (fun b hb => hl b (by simp [hb])) (h.diff a) (u.diff h (hl a (by simp)))

def mark (d x : Int) : Bool := decide
  (x % (3*d) = 0 ∨ x % (3*d) = 1 ∨ x % (3*d) = 3 ∨
   x % (3*d) = d ∨ x % (3*d) = d+1 ∨ x % (3*d) = d+3)

private theorem wrap {d : Int} (hd : 3 < d) (x : Int) :
    (x+d)%(3*d) = if x%(3*d)<2*d then x%(3*d)+d else x%(3*d)-2*d := by
  have hi := Int.emod_lt_of_pos x (show 0<3*d by omega)
  have lo := Int.emod_nonneg x (show 3*d≠0 by omega)
  rw [← Int.emod_add_emod x (3*d) d]
  split
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
  · rw [show x%(3*d)+d = x%(3*d)-2*d + 3*d by omega, Int.add_emod_right,
      Int.emod_eq_of_lt (by omega) (by omega)]

private theorem bits (a b c : Prop) [Decidable a] [Decidable b] [Decidable c]
    (h : (¬(a ↔ b)) ↔ c) : (decide a ^^ decide b) = decide c := by
  by_cases ha : a <;> by_cases hb : b <;> simp_all

theorem mark_balanced {d : Int} (hd : 3 < d) : balanced d (mark d) := by
  intro x
  unfold mark
  rw [show x+2*d=x+d+d by omega, wrap hd (x+d), wrap hd x]
  have hi := Int.emod_lt_of_pos x (show 0<3*d by omega)
  have lo := Int.emod_nonneg x (show 3*d≠0 by omega)
  split <;> split <;> apply bits <;> omega

theorem mark_asym {d : Int} (hd : 6 < d) : asym (mark d) := by
  intro j
  apply Classical.byContradiction
  intro bad
  have h (x : Int) (hx : x=0 ∨ x=1 ∨ x=3) :
      (j-x)%d = 0 ∨ (j-x)%d = 1 ∨ (j-x)%d = 3 := by
    have e : mark d x = mark d (j-x) :=
      Classical.byContradiction fun he => bad ⟨x,he⟩
    have he : mark d (j-x) = true := by
      rw [← e, mark, decide_eq_true_iff, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [mark, decide_eq_true_iff] at he
    rw [← Int.emod_emod_of_dvd (j-x) (show d ∣ 3*d from Int.dvd_mul_left _ _)]
    rcases he with e|e|e|e|e|e <;> rw [e] <;>
      simp [Int.emod_eq_of_lt (show (0 : Int) ≤ 1 by decide) (show 1<d by omega),
        Int.emod_eq_of_lt (show (0 : Int) ≤ 3 by decide) (show 3<d by omega)]
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h3 := h 3 (by omega)
  simp only [Int.sub_zero] at h0
  rw [← Int.emod_sub_emod j d _] at h1 h3
  have shift (x : Int) (h : 0 ≤ x ∧ x ≤ 3) :
      (x-3)%d = 0 ∨ (x-3)%d = 1 ∨ (x-3)%d = 3 → x = 3 := by
    intro hx
    by_cases v : x = 3
    · exact v
    rw [← Int.add_emod_right (x-3) d, Int.emod_eq_of_lt (by omega) (by omega)] at hx
    omega
  have hx := shift (j%d) (by omega) h3
  rw [hx, Int.emod_eq_of_lt (by omega) (by omega)] at h1
  omega


theorem compress {d : Int} (hd : 0 < d) {f : Word} (h : balanced d f)
    (u : asym f) (t : Int) :
    ∃ x, 1 ≤ x ∧ x ≤ d ∧ f (t+x) ≠ f (t-x) := by
  apply Classical.byContradiction
  intro bad
  have same (x : Int) (hx : 0 ≤ x) (hy : x ≤ d) : f (t+x) = f (t-x) := by
    by_cases he : x = 0
    · simp [he]
    exact Classical.byContradiction fun e => bad ⟨x,by omega,hy,e⟩
  have band (x : Int) (hx : 0 ≤ x) (hy : x ≤ d) : f (t+x+d) = f (t-x-d) := by
    have h1 := h (t+x)
    have h2 := h (t-x-2*d)
    rw [show t-x-2*d+d=t-x-d by omega, show t-x-2*d+2*d=t-x by omega] at h2
    have h3 := same (d-x) (by omega) (by omega)
    have ha : f (t+x+2*d) = f (t-x-2*d) := by
      rw [show t+x+2*d=t-(d-x)+3*d by omega, h.period,
        ← h.period (t-x-2*d), show t-x-2*d+3*d=t+(d-x) by omega, h3]
    have cancel (a b c : Bool) (he : (a ^^ b ^^ c) = a) : c = b := by
      cases a <;> cases b <;> cases c <;> revert he <;> decide
    rw [same x hx hy, ha, ← h2] at h1
    exact cancel _ _ _ h1
  obtain ⟨y,hy⟩ := u (2*t)
  let r := (y-t) % (3*d)
  let j := (y-t) / (3*d)
  have e : r + j*(3*d) = y-t := Int.emod_add_ediv_mul _ _
  have hi : r < 3*d := Int.emod_lt_of_pos _ (by omega)
  have lo : 0 ≤ r := Int.emod_nonneg _ (by omega)
  apply hy
  rw [show y = t+r+j*(3*d) by omega, show 2*t-(t+r+j*(3*d)) = t-r+(-j)*(3*d)
    by rw [Int.neg_mul]; omega, h.cycles, h.cycles]
  by_cases hv : r ≤ d
  · exact same r lo hv
  by_cases hw : r ≤ 2*d
  · rw [show t+r=t+(r-d)+d by omega, show t-r=t-(r-d)-d by omega]
    exact band (r-d) (by omega) (by omega)
  rw [show t+r=t-(3*d-r)+3*d by omega, h.period, ← h.period (t-r),
    show t-r+3*d=t+(3*d-r) by omega]
  exact (same (3*d-r) (by omega) (by omega)).symm

theorem detector {d : Int} (hd : 6 < d) (l : List Int)
    (hl : ∀ a ∈ l, generates d a) (t : Int) :
    ∃ x, 1 ≤ x ∧ x ≤ d ∧
      applyList l (mark d) (t+x) ≠ applyList l (mark d) (t-x) := by
  obtain ⟨h,u⟩ := arbitrary l hl (mark_balanced (by omega)) (mark_asym hd)
  exact compress (by omega) h u t


def row (x : Int) (f : Word) : Word := fun t => f (t+x) ^^ f (t-x)

theorem row_apply (l : List Int) (x : Int) (f : Word) :
    applyList l (row x f) = row x (applyList l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    have e : shiftDiff a (row x f) = row x (shiftDiff a f) := by
      funext t
      unfold shiftDiff row
      rw [combine, show t+a+x=t+x+a by omega, show t+a-x=t-x+a by omega]
    rw [applyList, applyList, e, ih]

theorem sparse_rows {d : Int} (hd : 6 < d) (l : List Int)
    (hl : ∀ a ∈ l, generates d a) (t : Int) :
    ∃ x, 1 ≤ x ∧ x ≤ d ∧ applyList l (row x (mark d)) t = true := by
  obtain ⟨x,hx,hx',he⟩ := detector hd l hl t
  refine ⟨x,hx,hx',?_⟩
  rw [row_apply]
  unfold row
  simp [he]

end ReachableSupport

#print axioms ReachableSupport.sparse_rows
