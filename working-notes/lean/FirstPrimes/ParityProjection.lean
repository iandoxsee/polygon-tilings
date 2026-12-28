import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Abel

/-! Cancellation in parity projections. All variables are abstract residues.
The arithmetic identification with a Lucas failure is a separate input. -/
namespace FirstPrimes.ParityProjection

variable {G : Type*} [CommMonoid G]

def diff (a : G) (f : G → ZMod 2) (x : G) : ZMod 2 := f (a*x) - f x

def project : List G → (G → ZMod 2) → (G → ZMod 2)
  | [], f => f
  | a :: l, f => diff a (project l f)

theorem commute (a b : G) (f : G → ZMod 2) :
    diff a (diff b f) = diff b (diff a f) := by
  funext x
  unfold diff
  rw [mul_left_comm b a x]
  abel

theorem move (a : G) (l : List G) (f : G → ZMod 2) :
    diff a (project l f) = project l (diff a f) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [project, project, commute, ih]

theorem move_all (l m : List G) (f : G → ZMod 2) :
    project l (project m f) = project m (project l f) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [project, ih, move]

theorem take_out {a : G} {l : List G} (ha : a ∈ l) (f : G → ZMod 2) :
    ∃ g, project l f = diff a g := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with eq|h
    · subst b; exact ⟨project l f,rfl⟩
    obtain ⟨g,hg⟩ := ih h
    exact ⟨diff b g,by rw [project,hg,commute]⟩

theorem fixed_pow {a : G} {f : G → ZMod 2} (h : diff a f = 0) (i : ℕ) (x : G) :
    f (a^i*x) = f x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    exact (sub_eq_zero.mp (show f (a*(a^i*x)) - f (a^i*x) = 0 from congrFun h _)).trans ih

theorem cancel {a t : G} {g : G → ZMod 2} {i n : ℕ}
    (gen : a^i = t) (cycle : t^n = 1) (odd : Odd n)
    (h : diff a (diff t g) = 0) : diff t g = 0 := by
  funext x
  have orbit (j : ℕ) : diff t g (t^j*x) = diff t g x := by
    rw [← gen, ← pow_mul]
    exact fixed_pow (by rw [gen];exact h) (i*j) x
  have telescopes (j : ℕ) : g (t^j*x) - g x = (j : ZMod 2) * diff t g x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,Nat.cast_succ,add_mul,one_mul,← ih]
      have e := orbit j
      unfold diff at e ⊢
      rw [← e]
      abel
  obtain ⟨k,hk⟩ := odd
  have cast : (n : ZMod 2) = 1 := by
    rw [hk,Nat.cast_add,Nat.cast_mul,Nat.cast_one,show ((2 : ℕ) : ZMod 2) = 0 by decide]
    simp
  have e := telescopes n
  rw [cast,one_mul,cycle,one_mul,sub_self] at e
  exact e.symm


/-- A nonzero projected difference survives arbitrarily many outside factors
whose powers cover an odd cycle of the test. -/
theorem survives (l mask : List G) (f : G → ZMod 2)
    (covers : ∀ a ∈ l, ∃ t ∈ mask, ∃ i n : ℕ, a^i = t ∧ t^n = 1 ∧ Odd n)
    (signal : project mask f ≠ 0) :
    project mask (project l f) ≠ 0 := by
  induction l with
  | nil => exact signal
  | cons a l ih =>
    obtain ⟨t,ht,i,n,gen,cyc,odd⟩ := covers a (by simp)
    have h := ih fun b hb => covers b (List.mem_cons_of_mem _ hb)
    obtain ⟨g,hg⟩ := take_out ht (project l f)
    rw [project, ← move, hg]
    intro bad
    exact h (hg.trans (cancel gen cyc odd bad))

theorem excludes (l mask : List G) (f target : G → ZMod 2)
    (covers : ∀ a ∈ l, ∃ t ∈ mask, ∃ i n : ℕ, a^i = t ∧ t^n = 1 ∧ Odd n)
    (signal : project mask f ≠ 0) (killed : project mask target = 0) :
    project l f ≠ target := by
  intro h
  exact survives l mask f covers signal (by rw [h,killed])

/-- The highest prime-power layer, or any single odd cycle. -/
theorem single (l : List G) (t : G) (n : ℕ) (f target : G → ZMod 2)
    (cyc : t^n = 1) (odd : Odd n)
    (covers : ∀ a ∈ l, ∃ i : ℕ, a^i = t)
    (signal : ∃ x, f (t*x) ≠ f x)
    (fixed : ∀ x, target (t*x) = target x) :
    project l f ≠ target := by
  apply excludes l [t] f target
  · intro a ha
    obtain ⟨i,hi⟩ := covers a ha
    exact ⟨t,by simp,i,n,hi,cyc,odd⟩
  · obtain ⟨x,hx⟩ := signal
    intro h
    exact hx (sub_eq_zero.mp (congrFun h x))
  · funext x
    exact sub_eq_zero.mpr (fixed x)

end FirstPrimes.ParityProjection
