import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic

/-! Shallow quartets. Folded inverse arithmetic in §3 of shallow.md.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.Shallow

def clearAt (p x : ℕ) : Prop := ∀ j : ℕ, x ≠ j*p+1 ∧ x+1 ≠ j*p
def admissible (p m : ℕ) : Prop :=
  clearAt p m ∧ clearAt p (2*m) ∧ clearAt p (4*m)

def half (p x : ℕ) : ℕ := if x%2=0 then x/2 else (p-x)/2
def fold (p : ℕ) : ℕ → ℕ
  | 0 => p/2
  | i+1 => half p (fold p i)
def total (p : ℕ) : ℕ → ℕ
  | 0 => fold p 0
  | i+1 => total p i + fold p (i+1)

def probes (p : ℕ) : Prop := ∀ k : ℕ, 1 ≤ k → 2^k < p → admissible p (2^k) →
    (total p k + (if k=1 then 1 else 0))%2=0

lemma small {p x : ℕ} (lo : 1<x) (hi : x+1<p) : clearAt p x := by
  intro j
  by_cases hj : j=0
  · subst j; simp; omega
  have := Nat.mul_le_mul_right p (show 1 ≤ j by omega)
  omega

lemma initial {p : ℕ} (hp : p ≥ 17) (odd : p%2=1) (e : probes p) :
    (p%16=7 ∧ 16 * fold p 3 + 1=7*p) ∨
    (p%16=13 ∧ 16 * fold p 3 + 1=5*p) := by
  have e1 := e 1 (by decide) (by norm_num; omega)
    ⟨small (by decide) (by norm_num; omega), small (by decide) (by norm_num; omega),
      small (by decide) (by norm_num; omega)⟩
  have hp' : 19≤p := by
    by_contra h
    have a : p=17 := by omega
    subst p
    exact (by decide : ¬(total 17 1 + (if (1:ℕ)=1 then 1 else 0))%2=0) e1
  have e2 := e 2 (by decide) (by norm_num; omega)
    ⟨small (by decide) (by norm_num; omega), small (by decide) (by norm_num; omega),
      small (by decide) (by norm_num; omega)⟩
  have f2 : fold p 2 % 2 = 1 := by
    simp only [total] at e1 e2
    norm_num at e1 e2
    omega
  have h3 : fold p 3=(p-fold p 2)/2 := by
    rw [fold,half,if_neg (by change fold p 2%2≠0; omega)]
  have h0 : fold p 0=p/2 := rfl
  have h1 : fold p 1=half p (fold p 0) := rfl
  have h2 : fold p 2=half p (fold p 1) := rfl
  simp [total] at e1
  unfold half at h1 h2
  split at h1 <;> split at h2 <;> omega

lemma clear_large {p x : ℕ} (hp : p ≥ 17) (lo : 1<x) (hi : x+1 < 4*p)
    (h : p%16=7 ∨ p%16=13) (hx : x%16=0 ∨ x=8) : clearAt p x := by
  intro j
  by_cases hj : j≥4
  · have := Nat.mul_le_mul_right p hj
    omega
  have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases this with h'|h'|h'|h' <;> subst j <;> omega

lemma valid {p i : ℕ} (hp : p ≥ 17) (h : p%16=7 ∨ p%16=13)
    (hi : 3≤i) (lt : 2^i<p) : admissible p (2^i) := by
  have t : 2^i%16=0 ∨ 2^i=8 := by
    by_cases a : i=3
    · subst i; decide
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ i by omega)
    left
    rw [pow_add]
    norm_num
  have : 8 ≤ 2^i := Nat.pow_le_pow_right (by decide : 2>0) hi
  exact ⟨clear_large hp (by omega) (by omega) h t,
    clear_large hp (by omega) (by omega) h (by omega),
    clear_large hp (by omega) (by omega) h (by omega)⟩

lemma mod_cycle (a b n : ℕ) (ha : 1<a) (h : 2^b % a=1) :
    2^n % a=2^(n%b) % a := by
  calc
    _ = (2^(n%b)* (2^b)^(n/b))%a := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ = _ := by rw [Nat.mul_mod,Nat.pow_mod (2^b),h,one_pow, Nat.mod_eq_of_lt ha,mul_one,Nat.mod_mod]

lemma no_five {p K : ℕ} (hp : p.Prime) (hk : 4 ≤ K) (eq : 5*p=8*2^K+1) : False := by
  have a := mod_cycle 5 4 K (by decide) (by decide)
  have b : K%4=3 := by
    have : K%4=0 ∨ K%4=1 ∨ K%4=2 ∨ K%4=3 := by omega
    rcases this with h|h|h|h <;> rw [h] at a <;> norm_num at a <;> omega
  obtain ⟨j,hj⟩ : ∃ j, K=4*j+3 := ⟨K/4,by omega⟩
  let w := 2^(j+1)
  have hw : 4 ≤ w := Nat.pow_le_pow_right (by decide : 2>0) (show 2 ≤ j+1 by omega)
  have eq' : 5*p=4*w^4+1 := by
    dsimp [w]
    rw [eq,hj,pow_add,mul_comm 4 j,pow_mul,pow_succ 2 j]
    ring
  let u := 2*w^2+1-2*w
  let v := 2*w^2+1+2*w
  have hu : u+2*w=2*w^2+1 := Nat.sub_add_cancel (by nlinarith)
  have prod : u*v=5*p := by rw [eq']; dsimp [v]; nlinarith [congrArg (· * (2*w^2+1+2*w)) hu]
  have uu : 5<u := by nlinarith
  have uv : u≤v := by dsimp [v]; omega
  have vp : v<p := by nlinarith
  have dvd : p ∣ u*v := by rw [prod]; exact dvd_mul_left _ _
  rcases hp.dvd_mul.mp dvd with a|a
  · have := Nat.le_of_dvd (by omega) a; omega
  · have := Nat.le_of_dvd (by omega) a; omega
end FirstPrimes.Shallow
