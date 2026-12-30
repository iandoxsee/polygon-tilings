import TailSlope
import Mathlib.Tactic.Linarith

namespace FirstPrimes.RoughLift
namespace Perturb

/-- Track the coefficients of the unperturbed slopes and their errors. -/
def Early (B C R v s : ℤ) : Prop :=
  ∃ x y a b : ℤ, 0 < y ∧ y < x ∧
  (∃ i j : ℤ, x*i+y*j = 1) ∧ x%2 ≠ y%2 ∧ a%2=x%2 ∧ b%2=y%2 ∧
  v = x*R + a*C ∧ s = y*R + b*C ∧ -B ≤ b ∧ b ≤ B ∧
  (x*b-y*a = B ∨ x*b-y*a = -B)

/-- A fold whose unperturbed remainder is zero lands here. -/
def AtZero (B C R v s : ℤ) : Prop :=
  s = B*C ∧ ∃ b : ℤ, b%2=1 ∧ v=R+b*C

private theorem approx {B C R y b s : ℤ} (py : 0 < y) (cp : 0 < C)
    (large : 4*B*C < R) (eq : s=y*R+b*C) (lo : -B ≤ b) (hi : b ≤ B) :
    R < 2*s := by
  have h : 0 ≤ B := by omega
  have hr : 0 < R := by nlinarith
  have h₁ := Int.mul_le_mul_of_nonneg_right lo cp.le
  have h₂ := Int.mul_le_mul_of_nonneg_right (show 1 ≤ y by omega) hr.le
  linarith

/-- Bound the new error coefficient using the perturbed determinant.
This avoids bounding each possible even quotient separately. -/
private theorem control {B C R y b s z t w : ℤ}
    (cp : 0 < C) (large : 4*B*C < R)
    (py : 0 < y) (lo : -B ≤ b) (hi : b ≤ B)
    (es : s=y*R+b*C) (ez : z=t*R+w*C)
    (pz : 0 < z) (lt : z < s)
    (par : t%2 ≠ y%2)
    (det : y*w-t*b = B ∨ y*w-t*b = -B) :
    0 ≤ t ∧ t < y ∧ -B ≤ w ∧ w ≤ B := by
  have bp : 0 ≤ B := by omega
  have rp : 0 < R := by nlinarith
  have sp := approx py cp large es lo hi
  have e : s*w-z*b = (y*w-t*b)*R := by rw [es,ez]; ring
  have d : -B*R ≤ s*w-z*b ∧ s*w-z*b ≤ B*R := by
    rw [e]; rcases det with h|h <;> rw [h] <;> constructor <;> nlinarith
  have h₁ := Int.mul_le_mul_of_nonneg_left lo pz.le
  have h₂ := Int.mul_le_mul_of_nonneg_left hi pz.le
  have h₃ := Int.mul_le_mul_of_nonneg_right lt.le bp
  have h₄ := Int.mul_le_mul_of_nonneg_left sp.le bp
  have sw : -3*B ≤ w ∧ w ≤ 3*B := by
    constructor
    · by_contra! bad
      have := Int.mul_lt_mul_of_pos_left bad (show 0 < s by omega)
      linarith
    · by_contra! bad
      have := Int.mul_lt_mul_of_pos_left bad (show 0 < s by omega)
      linarith
  have p : 0 ≤ t := by
    by_contra! bad
    have i := Int.mul_le_mul_of_nonneg_right (show t ≤ -1 by omega) rp.le
    have j := Int.mul_le_mul_of_nonneg_right sw.2 cp.le
    nlinarith
  have q : t < y := by
    by_contra! bad
    have h := Int.mul_le_mul_of_nonneg_right (show y+1 ≤ t by omega) rp.le
    have i := Int.mul_le_mul_of_nonneg_right sw.1 cp.le
    have j := Int.mul_le_mul_of_nonneg_right hi cp.le
    linarith
  have l := Int.mul_le_mul_of_nonneg_left lo p
  have r := Int.mul_le_mul_of_nonneg_left hi p
  have a := Int.mul_le_mul_of_nonneg_right (show t+1 ≤ y by omega) bp
  refine ⟨p,q,?_,?_⟩
  · by_contra! bad
    have := Int.mul_lt_mul_of_pos_left bad py
    rcases det with h|h <;> linarith
  · by_contra! bad
    have := Int.mul_lt_mul_of_pos_left bad py
    rcases det with h|h <;> linarith

private theorem fold {B C R v s z k : ℤ}
    (cp : 0 < C) (large : 4*B*C < R)
    (st : Early B C R v s) (pz : 0 < z) (lt : z < s)
    (eq : v=2*k*s+z ∨ 2*k*s=v+z) :
    Early B C R s z ∨ AtZero B C R s z := by
  obtain ⟨x,y,a,b,py,_,⟨i,j,ij⟩,par,pa,pb,ev,es,lo,hi,det⟩ := st
  have h : ∃ t w : ℤ, z=t*R+w*C ∧ t%2=x%2 ∧ w%2=a%2 ∧
      (y*w-t*b=B ∨ y*w-t*b= -B) ∧ ∃ l m : ℤ, y*l+t*m=1 := by
    rcases eq with eq|eq
    · refine ⟨x-2*(k*y),a-2*(k*b),?_,by omega,by omega,?_,j+2*k*i,i,?_⟩
      · rw [ev, es] at eq; linarith
      · rcases det with d|d
        · right; linarith
        · left; linarith
      · linarith
    · refine ⟨2*(k*y)-x,2*(k*b)-a,?_,by omega,by omega,?_,j+2*k*i,-i,?_⟩
      · rw [ev, es] at eq; linarith
      · rcases det with d|d
        · left; linarith
        · right; linarith
      · linarith
  obtain ⟨t,w,ez,pt,pw,det',⟨l,m,lm⟩⟩ := h
  obtain ⟨ht,hy,hw,hb⟩ := control cp large py lo hi es ez pz lt (by omega) det'
  rcases ht.eq_or_lt with zero|pos
  · right
    subst t
    have oy := Int.eq_one_of_dvd_one py.le ⟨l, by linarith⟩
    subst y
    refine ⟨?_,b,by omega,by linarith⟩
    have bp : 0 ≤ B := by omega
    rw [zero_mul,zero_add] at ez
    rcases det' with d|d
    · have : w=B := by linarith
      rw [this] at ez
      exact ez
    · have : w= -B := by linarith
      rw [this] at ez
      nlinarith
  · exact .inl ⟨y,t,b,w,pos,hy,⟨l,m,lm⟩,by omega,pb,by omega,es,ez,hw,hb,det'⟩

private theorem terminal {B C R v s z k : ℤ} (cp : 1 < C)
    (hr : R % (2*C) = 1) (st : AtZero B C R v s)
    (eq : v=2*k*s+z ∨ 2*k*s=v+z) :
    z%(2*C)=C-1 ∨ z%(2*C)=C+1 := by
  obtain ⟨rfl,b,p,rfl⟩ := st
  have h : R=1+2*C*(R/(2*C)) := by
    have := Int.emod_add_mul_ediv R (2*C)
    rw [hr] at this
    exact this.symm
  have i : b=1+2*(b/2) := by omega
  rcases eq with eq|eq
  · right
    have e : z = (C+1)+2*C*(R/(2*C)+b/2-k*B) := by
      have := congrArg (· * C) i
      linarith
    rw [e, Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
  · left
    have e : z = (C-1)+2*C*(k*B-R/(2*C)-b/2-1) := by
      have := congrArg (· * C) i
      linarith
    rw [e, Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]

end Perturb

open Perturb in
/-- Every positive visit in the perturbed Euclidean path either still has
large second slope, has the special slope B*C, or descends from that slope
with the two specified residue classes. In the application B = 2g.
The size condition only needs R > 4*B*C. -/
theorem perturbReach (B C R j u v s : ℕ) (bEven : B%2=0) (hj : j%2=1)
    (hp : B.Coprime j) (jb : j<B) (cp : 1<C) (Rmod : R%(2*C)=1)
    (large : 4*B*C < R) (init : u=j*R+C ∨ u+C=j*R)
    (path : TailReach (B*R) u v s) :
    R ≤ 2*s ∨ s=B*C ∨ ∃ z, 0<z ∧ z<B*C ∧
    (z%(2*C)=C-1 ∨ z%(2*C)=C+1) ∧ TailReach (B*C) z v s := by
  have rpos : (0 : ℤ) < C := by omega
  have huge : (4:ℤ)*B*C < R := by exact_mod_cast large
  have rem : (R:ℤ) % (2*C) = 1 := by exact_mod_cast Rmod
  have inv : Early B C R v s ∨ AtZero B C R v s ∨ ∃ z, 0<z ∧ z<B*C ∧
      (z%(2*C)=C-1 ∨ z%(2*C)=C+1) ∧ TailReach (B*C) z v s := by
    induction path with
    | start =>
      left
      have bez := Nat.gcd_eq_gcd_ab B j
      rw [hp.gcd_eq_one] at bez
      rcases init with h|h
      · refine ⟨B,j,0,1,by omega,by omega,⟨_,_,bez.symm⟩,by omega,by omega,by omega,?_,?_,
          by omega,by omega,Or.inl (by ring)⟩
        · push_cast; ring
        · rw [h]; push_cast; ring
      · refine ⟨B,j,0,-1,by omega,by omega,⟨_,_,bez.symm⟩,by omega,by omega,by omega,?_,?_,
          by omega,by omega,Or.inr (by ring)⟩
        · push_cast; ring
        · have e : (u:ℤ)+C=j*(R:ℤ) := by exact_mod_cast h
          linarith
    | @step v s z k old hk pz lt he ih =>
      have eq : (v:ℤ)=2*(k:ℤ)*s+z ∨ 2*(k:ℤ)*s=v+z := by exact_mod_cast he
      rcases ih with a|a|⟨w,p,l,c,d⟩
      · rcases Perturb.fold rpos huge a (by omega) (by omega) eq with b|b
        · exact .inl b
        · exact .inr (.inl b)
      · have bound : z < B*C := by have := a.1; exact_mod_cast (show (z:ℤ)<B*(C:ℤ) from
            lt_of_lt_of_eq (by exact_mod_cast lt : (z:ℤ)<s) this)
        have e := Perturb.terminal (by omega) rem a eq
        right; right
        have hs : s = B*C := by exact_mod_cast a.1
        refine ⟨z,pz,bound,?_,by rw [hs]; exact .start⟩
        have cm : ((z % (2*C) : ℕ) : ℤ) = (z:ℤ)%(2*C) := by push_cast; rfl
        rw [←cm] at e
        omega
      · exact .inr (.inr ⟨w,p,l,c,.step d hk pz lt he⟩)
  rcases inv with ⟨x,y,a,b,py,_,_,_,_,_,_,es,lo,hi,_⟩|h|h
  · have := Perturb.approx py rpos huge es lo hi
    left; omega
  · exact .inr (.inl (by exact_mod_cast h.1))
  · exact .inr (.inr h)

#print axioms perturbReach

/-- In a shared-prime path every odd multiple of the denominator among
the positive smaller slopes is still in the large-slope range. -/
theorem oddSlopeLarge (g C R f j u v s : ℕ)
    (hg : ∃ i : ℕ, g = 2^i) (hc : ∃ i : ℕ, C = 2^i)
    (ce : C%2=0) (bound : f>3) (fo : f%2=1) (avoid : ¬ f ∣ C-1 ∧ ¬ f ∣ C+1)
    (hj : j%2=1) (jb : j<2*g) (Rmod : R%(2*C)=1) (large : 4*(2*g)*C<R)
    (init : u=j*R+C ∨ u+C=j*R)
    (path : TailReach (2*g*R) u v s) (odd : ∃ n : ℕ, s=(g*f)*(2*n+1)) :
    R ≤ 2*s := by
  have cp : 0 < C := by
    obtain ⟨i,hi⟩ := hc
    rw [hi]
    exact Nat.pow_pos (by decide)
  have cop : Nat.Coprime (2*g) j := by
    have h : Nat.Coprime 2 j := by
      unfold Nat.Coprime
      rw [Nat.gcd_rec, hj]
      decide
    obtain ⟨i,hi⟩ := hg
    rw [hi,← pow_succ']
    exact h.pow_left _
  rcases perturbReach (2*g) C R j u v s (by omega) hj cop jb (by omega)
      Rmod large init path with h|h|⟨z,_,lt,res,tail⟩
  · exact h
  · obtain ⟨n,hn⟩ := odd
    have eq : 2*C=f*(2*n+1) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0<g by omega)
      calc
        _ = 2*g*C := by ring
        _ = _ := by rw [← h,hn,mul_assoc]
    have : f*(2*n+1)%2=1 := by rw [Nat.mul_mod,fo];omega
    omega
  · exact (tailNoTie g C f z v s hg hc ce bound fo avoid res lt tail odd).elim

#print axioms oddSlopeLarge
end FirstPrimes.RoughLift
