import Std

/-! Diagonal tests on two moving Lucas indices. No algebra libraries. -/
namespace PairDiagonal

def U (P Q : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | n+2 => P * U P Q (n+1) - Q * U P Q n

variable {P Q : Int}

/-- Character axioms valid for the Legendre character extended by zero. -/
structure Test where
  χ : Int → Int
  zero : χ 0 = 0
  one : χ 1 = 1
  mul : ∀ x y, χ (x*y) = χ x * χ y
  drop : ∀ x y, χ x = 0 → χ (x+y) = χ y
  unit : ∀ x, χ x ≠ 0 → χ x * χ x = 1

def f (T : Test) (P Q : Int) (n : Nat) := T.χ (U P Q n)

theorem step (P Q : Int) (n : Nat) : U P Q (n+2) = P * U P Q (n+1) - Q * U P Q n := rfl

theorem add (P Q : Int) (m n : Nat) :
    U P Q (m+n+1) =
    U P Q (m+1) * U P Q (n+1) - Q * U P Q m * U P Q n := by
  match n with
  | 0 => simp [U]
  | 1 => simp [U]; grind
  | n+2 =>
    have h := add P Q m n
    have j := add P Q m (n+1)
    rw [step P Q n] at j
    rw [show m+(n+2)+1 = m+n+1+2 by omega, step P Q (m+n+1), step P Q (n+1), step P Q n]
    grind

theorem det (P Q : Int) (n k : Nat) :
    U P Q (n+k) * U P Q (k+1) - U P Q k * U P Q (n+k+1) =
    Q^k * U P Q n := by
  induction k with
  | zero => simp [U]
  | succ k ih =>
    rw [step P Q k, Nat.add_succ, step P Q (n+k), Int.pow_succ]
    grind

theorem Test.pow (T : Test) (x : Int) (n : Nat) :
    T.χ (x^n) = (T.χ x)^n := by
  induction n with
  | zero => simp [T.one]
  | succ n ih => rw [Int.pow_succ, T.mul, ih, Int.pow_succ]

theorem signPow {x : Int} (hx : x*x=1) (n : Nat) :
    x^n = if n%2=1 then x else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, ih]
    split <;> split <;> first | omega | grind

variable {T : Test} {d p q : Nat}

theorem erase {x y : Int} (h : T.χ x = 0) : T.χ (y-x) = T.χ y := by
  rw [show y-x=(-1)*x+y by grind, T.drop]
  rw [T.mul,h,Int.mul_zero]

theorem shift (hd : f T P Q d = 0) (n : Nat) :
    f T P Q (d+n) = f T P Q (d+1) * f T P Q n := by
  cases n with
  | zero => simpa [f,U,T.zero] using hd
  | succ n =>
    unfold f at *
    rw [← Nat.add_assoc, add, erase, T.mul]
    rw [T.mul,T.mul,hd]; simp

theorem jump (hd : f T P Q d = 0) (m n : Nat) :
    f T P Q (d*m+n) = (f T P Q (d+1))^m * f T P Q n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm (d*m), Nat.add_assoc, shift hd, ih, Int.pow_succ]
    grind

theorem vanish (hd : f T P Q d = 0) (m : Nat) : f T P Q (d*m)=0 := by
  simpa [f,U,T.zero] using jump hd m 0

theorem cassini (hd : f T P Q d = 0) :
    f T P Q (d+1) * f T P Q (d+1) = (T.χ Q)^d := by
  have h := congrArg T.χ (det P Q 1 d)
  unfold f at *
  rw [Nat.add_comm 1 d, erase, T.mul, T.mul, T.pow, U,T.one,Int.mul_one] at h
  · exact h
  · rw [T.mul, hd, Int.zero_mul]

theorem signed {x : Int} (h : x*x=1) : x=1 ∨ x= -1 := by
  have h1 : (x-1)*(x+1)=0 := by grind
  rcases Int.mul_eq_zero.mp h1 with j|j <;> omega

theorem qpow (hd : f T P Q d = 0) (hq : T.χ Q ≠ 0) :
    (T.χ Q)^d=1 := by
  have h := cassini hd
  rw [signPow (T.unit _ hq)] at *
  split at h <;> simp_all
  have j := T.unit _ (show T.χ (U P Q (d+1)) ≠ 0 by
    change f T P Q (d+1) ≠ 0; intro hh; rw [hh,Int.zero_mul] at h; omega)
  unfold f at h
  omega

theorem reflect (hd : f T P Q d = 0) (hq : T.χ Q ≠ 0)
    {n k m : Nat} (hk : k%2=1) (h : n+k=d*m) :
    f T P Q n = T.χ Q * T.χ (-1) * (f T P Q (d+1))^m * f T P Q k := by
  have h0 := vanish hd m
  have h1 := jump hd m 1
  have h2 : T.χ (-1)*f T P Q k*f T P Q (d*m+1) = T.χ Q*f T P Q n := by
    have j := congrArg T.χ (det P Q n k)
    rw [h, Int.sub_eq_add_neg, T.drop, ←Int.neg_one_mul, T.mul, T.mul,
        T.mul, T.pow, signPow (T.unit _ hq), if_pos hk] at j
    · unfold f; rw [←j]; grind
    · rw [T.mul, show T.χ (U P Q (d*m)) = 0 from h0, Int.zero_mul]
  have h3 : f T P Q 1 = 1 := T.one
  rw [h1,h3,Int.mul_one] at h2
  have hu := T.unit _ hq
  grind

def Same (d p q : Nat) : Prop := ∃ t, q=d*t+p ∨ q+p=d*t

theorem oddMul {a b : Nat} (ha : a%2=1) (hb : b%2=1) : a*b%2=1 := by
  rw [Nat.mul_mod,ha,hb]

theorem oddExp {a : Nat} (ha : a%2=1) (i : Nat) : a^i%2=1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.pow_succ]; exact oddMul ih ha

theorem oddRaise {x : Int} (h : x*x=1) (n : Nat) {w : Nat} (hw : w%2=1) :
    x^(n*w)=x^n := by
  rw [signPow h, signPow h n, Nat.mul_mod, hw, Nat.mul_one, Nat.mod_mod]

theorem sameSign (hd : f T P Q d = 0) (hq : T.χ Q ≠ 0)
    (hp : p%2=1) (hs : Same d p q) :
    ∃ s : Int, s*s=1 ∧ ∀ w : Nat, w%2=1 → f T P Q (q*w)=s*f T P Q (p*w) := by
  have hz := cassini hd
  rw [qpow hd hq] at hz
  obtain ⟨m,hm⟩ := hs
  have hz' : (f T P Q (d+1))^m * (f T P Q (d+1))^m = 1 := by
    rw [signPow hz]; split <;> simp [hz]
  rcases hm with h|h
  · refine ⟨_, hz', ?_⟩
    intro w hw
    rw [h, Nat.add_mul, Nat.mul_assoc, jump hd, oddRaise hz _ hw]
  · refine ⟨T.χ Q*T.χ (-1)*(f T P Q (d+1))^m, ?_, ?_⟩
    · have hm1 : T.χ (-1)*T.χ (-1)=1 := by rw [←T.mul]; exact T.one
      have hu := T.unit _ hq
      grind
    intro w hw
    have he : q*w+p*w=d*(m*w) := by rw [←Nat.add_mul,h,Nat.mul_assoc]
    rw [reflect hd hq (oddMul hp hw) he, oddRaise hz _ hw]

/-- Multiplication by the square of p reverses signs on all odd inputs. -/
def Reverses (T : Test) (P Q : Int) (p : Nat) :=
  ∀ w : Nat, w%2=1 → f T P Q (p*(p*w)) = - f T P Q w

theorem oddRank (hd : f T P Q d = 0) (hq : T.χ Q ≠ 0)
    (hneg : T.χ (-1)= -1) (ho : d%2=1) (hp : p%2=1)
    (hs : d ∣ p*p+1) : Reverses T P Q p := by
  have hQ := qpow hd hq
  rw [signPow (T.unit _ hq), if_pos ho] at hQ
  have hz := cassini hd
  rw [qpow hd hq] at hz
  obtain ⟨m,hm⟩ := hs
  have hm0 : m%2=0 := by
    have h := oddMul hp hp
    have j := congrArg (fun n : Nat => n%2) hm
    dsimp at j
    rw [Nat.mul_mod d,ho,Nat.one_mul,Nat.mod_mod] at j
    omega
  intro w hw
  have e : p*(p*w)+w=d*(m*w) := by
    rw [← Nat.mul_assoc d, ←hm, Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  rw [reflect hd hq hw e, oddRaise hz _ hw, signPow hz,hm0,hQ,hneg]
  simp

/-- Only the half-step has to be nonzero. Exact order is unnecessary. -/
theorem atHalf {k : Nat} (hd : f T P Q (k+k)=0)
    (hh : f T P Q k ≠ 0) (hq : T.χ Q ≠ 0)
    (hk : k%2=0) : f T P Q (k+k+1) = T.χ (-1) := by
  have e := det P Q k k
  have eq : U P Q k * U P Q (k+k+1) =
      U P Q (k+k)*U P Q (k+1) + (-1)*(Q^k * U P Q k) := by omega
  have h := congrArg T.χ eq
  unfold f at *
  rw [T.mul,T.drop,T.mul,T.mul,T.pow,signPow (T.unit _ hq),hk] at h
  · simp at h
    exact Int.eq_of_mul_eq_mul_left hh (by rw [h,Int.mul_comm])
  · rw [T.mul,hd,Int.zero_mul]

theorem evenRank {k : Nat} (hd : f T P Q (k+k) = 0)
    (hh : f T P Q k ≠ 0) (hq : T.χ Q ≠ 0)
    (hneg : T.χ (-1)= -1) (hk : k%2=0)
    (hs : ∃ m, m%2=1 ∧ p*p=(k+k)*m+1) : Reverses T P Q p := by
  obtain ⟨m,hm,he⟩ := hs
  intro w hw
  rw [← Nat.mul_assoc,he,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,
    jump hd,atHalf hd hh hq hk,hneg,
    signPow (x:= -1) (by decide), if_pos (oddMul hm hw)]
  simp

theorem diagonal {w : Nat} {C : Int} (hd : f T P Q d = 0)
    (hq : T.χ Q ≠ 0) (hp : p%2=1) (hs : Same d p q)
    (hw : w%2=1) (hu : f T P Q (p*w) ≠ 0)
    (block : C * U P Q (p*w) * U P Q (q*w) =
             U P Q w * U P Q (p*(q*w))) :
    T.χ C = f T P Q w * f T P Q (p*(p*w)) := by
  obtain ⟨s,hsq,h⟩ := sameSign hd hq hp hs
  have he := congrArg T.χ block
  rw [T.mul,T.mul,T.mul] at he
  change T.χ C * f T P Q (p*w) * f T P Q (q*w) =
             f T P Q w * f T P Q (p*(q*w)) at he
  rw [h w hw,show p*(q*w)=q*(p*w) by grind,h _ (oddMul hp hw)] at he
  have hunit := T.unit _ hu
  change f T P Q (p*w)*f T P Q (p*w)=1 at hunit
  grind

theorem survives (hr : Reverses T P Q p) {w : Nat}
    (hw : w%2=1) (hu : f T P Q w ≠ 0) : f T P Q (p*w) ≠ 0 := by
  intro h
  have j := vanish h p
  rw [Nat.mul_comm (p*w),hr w hw] at j
  omega

theorem tower (hd : f T P Q d = 0) (hq : T.χ Q ≠ 0)
    (hp : p%2=1) (hq' : q%2=1) (hs : Same d p q)
    (hr : Reverses T P Q p) (i j : Nat) :
    f T P Q (p^i*q^j) ≠ 0 := by
  induction i with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    obtain ⟨s,hsq,h⟩ := sameSign hd hq hp hs
    induction j with
    | zero =>
      rw [Nat.pow_zero]
      change T.χ 1 ≠ 0
      rw [T.one]; decide
    | succ j ih =>
      have hw := oddExp hq' j
      rw [Nat.pow_succ,Nat.mul_comm,h _ hw]
      exact Int.mul_ne_zero (by intro a; rw [a,Int.zero_mul] at hsq; omega)
        (survives hr hw ih)
  | succ i ih =>
    rw [Nat.pow_succ,Nat.mul_comm (p^i),Nat.mul_assoc]
    exact survives hr (oddMul (oddExp hp i) (oddExp hq' j)) ih

/-- An arbitrary odd starting factor works if its term is locally nonzero. -/
theorem nonsquare {w : Nat} {C : Int} (hd : f T P Q d = 0)
    (hq : T.χ Q ≠ 0) (hp : p%2=1) (hs : Same d p q)
    (hr : Reverses T P Q p) (hw : w%2=1) (hu : f T P Q w ≠ 0)
    (block : C * U P Q (p*w) * U P Q (q*w) =
             U P Q w * U P Q (p*(q*w))) : T.χ C = -1 := by
  rw [diagonal hd hq hp hs hw (survives hr hw hu) block, hr w hw,
      Int.mul_neg, show f T P Q w * f T P Q w=1 from T.unit _ hu]

theorem allPowers (hd : f T P Q d = 0) (hq : T.χ Q ≠ 0)
    (hp : p%2=1) (hq' : q%2=1) (hs : Same d p q)
    (hr : Reverses T P Q p) (i j : Nat) {C : Int}
    (block : let w := p^i*q^j
             C * U P Q (p*w) * U P Q (q*w) =
             U P Q w * U P Q (p*(q*w))) : T.χ C = -1 :=
  nonsquare hd hq hp hs hr (oddMul (oddExp hp i) (oddExp hq' j))
    (tower hd hq hp hq' hs hr i j) block

theorem liftPow {a b m : Int} (h : m ∣ a-b) (e : Nat) : m ∣ a^e-b^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Int.pow_succ,Int.pow_succ,
      show a^e*a-b^e*b=(a^e-b^e)*a+b^e*(a-b) by grind]
    exact Int.dvd_add (Int.dvd_trans ih (Int.dvd_mul_right _ _)) (Int.dvd_trans h (Int.dvd_mul_left _ _))

theorem noSquare {C : Int} (hc : T.χ C = -1) (y : Int) : C ≠ y*y := by
  intro h
  rw [h,T.mul] at hc
  by_cases z : T.χ y=0
  · rw [z,Int.zero_mul] at hc; omega
  rw [T.unit _ z] at hc; omega

theorem mulExp (a b : Int) (n : Nat) : (a*b)^n = a^n * b^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ,ih,Int.pow_succ,Int.pow_succ]; grind

/-- Recover the sign before testing the old prime. Inputs are the local
    congruences from the order argument, not the sign of the global factor. -/
theorem noTwist {C m b σ ε y : Int} {e : Nat}
    (hc : T.χ C = -1) (hm : ¬m ∣ (2 : Int))
    (hσ : σ*σ=1) (hε : ε*ε=1)
    (hC : m ∣ C-1) (hy : m ∣ y*y-1)
    (ho : e=0 ∨ (m ∣ b-ε ∧ T.χ (ε*b)=1)) :
    C ≠ σ * b^e * (y*y) := by
  intro he
  have hb : m ∣ b^e-ε^e := by
    rcases ho with h|h
    · simp [h]
    · exact liftPow h.1 e
  have t : m ∣ C - σ*ε^e := by
    rw [he, show σ*b^e*(y*y)-σ*ε^e =
      σ*b^e*(y*y-1) + σ*(b^e-ε^e) by grind]
    exact Int.dvd_add (Int.dvd_trans hy (Int.dvd_mul_left _ _)) (Int.dvd_trans hb (Int.dvd_mul_left _ _))
  have s := Int.dvd_sub hC t
  rw [show C-1-(C-σ*ε^e)=σ*ε^e-1 by grind, signPow hε] at s
  have tag : σ=ε^e := by
    rw [signPow hε]
    split <;> split at s <;> rcases signed hσ with h|h <;>
      rcases signed hε with a|a <;> first | omega | (rw [h] at s; (try rw [a] at s); exact False.elim (hm (Int.dvd_neg.mp s)))
  rcases ho with h|h
  · rw [h] at tag he
    simp at tag
    simp [tag] at he
    exact noSquare hc y he
  · rw [tag,←mulExp] at he
    rw [he,T.mul,T.pow,h.2,Int.one_pow,Int.one_mul] at hc
    exact noSquare hc y rfl


/- A concrete character, checked by residue arithmetic. The two sequences
   (2,-9) and (2,5) have different root types and the same mod-seven test. -/
def table (a : Int) : Int :=
  if a = 0 then 0 else if a = 1 ∨ a = 2 ∨ a = 4 then 1 else -1

def seven : Test where
  χ a := table (a%7)
  zero := by decide
  one := by decide
  mul := by
    intro x y
    have finite : ∀ i j : Fin 7,
        table (((i.val : Int)*j.val)%7) = table i.val * table j.val := by decide
    have h := finite ⟨(x%7).toNat,by omega⟩ ⟨(y%7).toNat,by omega⟩
    dsimp at h
    rw [Int.mul_emod]
    simpa only [Int.toNat_of_nonneg (show x%7≥0 by omega),
      Int.toNat_of_nonneg (show y%7≥0 by omega)] using h
  drop := by
    intro x y h
    have : x%7=0 := by unfold table at h; split at h <;> first | assumption | split at h <;> omega
    rw [Int.add_emod,this,Int.zero_add,Int.emod_emod]
  unit := by
    intro x h
    unfold table at *
    split
    · rename_i a; simp [a] at h
    · split <;> decide

def InEight (p : Nat) := p%8=3 ∨ p%8=5

theorem eightSq (h : InEight p) : ∃ m, m%2=1 ∧ p*p=(4+4)*m+1 := by
  unfold InEight at h
  rcases h with h|h
  · have he : p=8*(p/8)+3 := by omega
    refine ⟨8*(p/8)*(p/8)+6*(p/8)+1, by rw [Nat.mul_assoc]; omega, ?_⟩
    grind
  · have he : p=8*(p/8)+5 := by omega
    refine ⟨8*(p/8)*(p/8)+10*(p/8)+3, by rw [Nat.mul_assoc]; omega, ?_⟩
    grind

theorem eightFamily (hc : Q= -9 ∨ Q=5)
    (hp : InEight p) (hq : InEight q) (hle : p≤q)
    (i j : Nat) {C : Int}
    (block : let w := p^i*q^j
             C * U 2 Q (p*w) * U 2 Q (q*w) =
             U 2 Q w * U 2 Q (p*(q*w))) : seven.χ C = -1 := by
  have hd : f seven 2 Q (4+4)=0 := by rcases hc with rfl|rfl <;> decide
  have hh : f seven 2 Q 4≠0 := by rcases hc with rfl|rfl <;> decide
  have hu : seven.χ Q≠0 := by rcases hc with rfl|rfl <;> decide
  have hr := evenRank hd hh hu (by decide) (by decide) (eightSq hp)
  unfold InEight at hp hq
  have hs : Same (4+4) p q := by
    by_cases h : p%8=q%8
    · exact ⟨(q-p)/8, Or.inl (by omega)⟩
    · exact ⟨(q+p)/8, Or.inr (by omega)⟩
  exact allPowers hd hu (by omega) (by omega) hs hr i j block

#print axioms oddRank
#print axioms evenRank
#print axioms allPowers
#print axioms noTwist
#print axioms eightFamily
end PairDiagonal

namespace PairDiagonal

/-- No zero at any odd index if the second coefficient has negative character. -/
theorem odd_no_return {T : Test} {P Q : Int} {n : Nat}
    (hn : n%2=1) (hq : T.χ Q = -1) : f T P Q n ≠ 0 := by
  intro hd
  have hu : T.χ Q ≠ 0 := by omega
  have h := qpow hd hu
  rw [signPow (T.unit _ hu),if_pos hn] at h
  omega

#print axioms odd_no_return
end PairDiagonal
