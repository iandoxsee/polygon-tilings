import Std

/-! Signed sampling for integer roots. The same odd prime and the same exact
    exponent transfer. Primality is used in the form of Euclid's lemma. -/
namespace SignedStride

def U (P Q : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | n+2 => P * U P Q (n+1) - Q * U P Q n

def PrimeLaw (p : Int) : Prop :=
  p ≠ 0 ∧ ∀ x y : Int, p ∣ x * y → p ∣ x ∨ p ∣ y

def Witness (p P Q : Int) (n r : Nat) : Prop :=
  (¬ p ∣ P^2 - 4*Q) ∧ (∀ k : Nat, p ∣ U P Q k ↔ n ∣ k) ∧
  p^(2*r+1) ∣ U P Q n ∧ ¬ p^(2*r+2) ∣ U P Q n

def tau (n : Nat) : Nat :=
  if n % 2 = 1 then 2*n else if n % 4 = 2 then n/2 else n

theorem tauBound {n : Nat} (hn : 2 < n) : 2 < tau n := by
  unfold tau
  split <;> first | omega | split <;> omega

theorem tauPos {n : Nat} (hn : 1 < n) : 0 < tau n := by
  unfold tau
  split <;> first | omega | split <;> omega

theorem involution (n : Nat) : tau (tau n) = n := by
  unfold tau
  repeat' first | omega | split

theorem evenTimes {k m : Nat} (he : k % 2 ≠ 1) (ho : m % 2 = 1) :
    2*m ∣ k ↔ m ∣ k := by
  constructor
  · exact fun h => Nat.dvd_trans (Nat.dvd_mul_left _ _) h
  · rintro ⟨r,rfl⟩
    rw [Nat.mul_mod,ho] at he
    have hr : r = 2*(r/2) := by omega
    exact ⟨r/2, by conv => lhs; rw [hr]
                   grind⟩

theorem oddDiv {k m : Nat} (ho : m % 2 = 1) : m ∣ 2*k ↔ m ∣ k := by
  rw [← evenTimes (by omega) ho]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide), Nat.mul_dvd_mul_left _⟩

theorem noEven {k m : Nat} (ho : k % 2 = 1) : ¬2*m ∣ k := by
  intro h
  have t := Nat.dvd_trans (Nat.dvd_mul_right 2 m) h
  omega

theorem shift {n k : Nat} :
    (if k % 2 = 1 then (tau n ∣ 2*k ∧ ¬ tau n ∣ k) else tau n ∣ k) ↔ n ∣ k := by
  by_cases h : n%2=1
  · simp only [tau,if_pos h]
    split
    · rename_i hk
      simp only [noEven (m:=n) hk, not_false_eq_true, and_true]
      exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide), Nat.mul_dvd_mul_left _⟩
    · exact evenTimes (by assumption) h
  simp only [tau,if_neg h]
  by_cases b : n%4=2
  · have hm : n/2 % 2 = 1 := by omega
    rw [if_pos b]
    have e : 2*(n/2)=n := by omega
    split
    · rename_i hk
      rw [oddDiv hm]
      have u := noEven (m:=n/2) hk
      rw [e] at u
      simp [u]
    · rw [← evenTimes (by assumption) hm,e]
  rw [if_neg b]
  split
  · rename_i hk
    have bad : ¬n ∣ 2*k := by
      intro t
      have u := Nat.dvd_trans (show 4 ∣ n by omega) t
      omega
    have u : ¬n ∣ k := fun t => bad (Nat.dvd_mul_left_of_dvd t _)
    simp [bad,u]
  · rfl

theorem powerMul (a : Int) (d k : Nat) : a^(d*k) = (a^d)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Int.pow_add, ih, Int.pow_succ]

theorem signpow (b : Int) (k : Nat) :
    (-b)^k = if k % 2 = 1 then -(b^k) else b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, ih, Int.pow_succ]
    split <;> split <;> first | omega | grind

theorem pow1 (a : Int) : a^1 = a := by rw [Int.pow_succ,Int.pow_zero,Int.one_mul]

theorem binet (a b : Int) (k : Nat) :
    (a-b) * U (a+b) (a*b) k = a^k-b^k := by
  match k with
  | 0 => simp [U]
  | 1 => simp [U,pow1]
  | k+2 =>
    have ih := binet a b k
    have jh := binet a b (k+1)
    rw [U, Int.pow_succ a (k+1), Int.pow_succ b (k+1)]
    have ha := Int.pow_succ a k
    have hb := Int.pow_succ b k
    grind

variable {p : Int}

theorem cancel (hp : PrimeLaw p) {x y : Int} (hx : ¬p ∣ x) (e : Nat) :
    p^e ∣ x*y ↔ p^e ∣ y := by
  induction e generalizing y with
  | zero => simp
  | succ e ih =>
    rw [Int.pow_succ]
    constructor
    · intro h
      have h1 := Int.dvd_trans (Int.dvd_mul_left (p^e) p) h
      obtain ⟨z,rfl⟩ := (hp.2 _ _ h1).resolve_left hx
      rw [show x*(p*z)=x*z*p by grind,Int.mul_dvd_mul_iff_right hp.1] at h
      rw [Int.mul_comm p z]
      exact Int.mul_dvd_mul_right _ ((ih).mp h)
    · exact fun h => Int.dvd_trans h (Int.dvd_mul_left _ _)

theorem divpow (hp : PrimeLaw p) {x : Int} (hx : ¬p ∣ x) (e : Nat) :
    ¬p ∣ x^e := by
  induction e with
  | zero =>
    rw [Int.pow_zero]
    exact fun h => hx (Int.dvd_trans h (Int.one_dvd x))
  | succ e ih =>
    rw [Int.pow_succ]
    exact fun h => hx ((hp.2 _ _ h).resolve_left ih)

theorem witness_gap (hp : PrimeLaw p) (a b : Int) (n r : Nat) :
    Witness p (a+b) (a*b) n r ↔
    (¬p ∣ a-b) ∧ (∀ k : Nat, p ∣ a^k-b^k ↔ n ∣ k) ∧
    p^(2*r+1) ∣ a^n-b^n ∧ ¬p^(2*r+2) ∣ a^n-b^n := by
  unfold Witness
  have discr : (a+b)^2 - 4*(a*b) = (a-b)*(a-b) := by grind
  rw [discr]
  by_cases hab : p ∣ a-b
  · have t := Int.dvd_trans hab (Int.dvd_mul_right (a-b) (a-b))
    simp [t,hab]
  have u : ¬ p ∣ (a-b)*(a-b) := fun h => hab ((hp.2 _ _ h).resolve_left hab)
  have eq (i j : Nat) : p^i ∣ a^j-b^j ↔ p^i ∣ U (a+b) (a*b) j := by
    rw [←binet, cancel hp hab]
  have lin (j : Nat) : p ∣ a^j-b^j ↔ p ∣ U (a+b) (a*b) j := by
    simpa only [pow1] using eq 1 j
  simp only [u,hab,lin,eq]

theorem signs (hp : PrimeLaw p) (h2 : ¬p ∣ 2) {x y : Int} (hx : ¬p ∣ x) :
    p ∣ x+y ↔ (p ∣ (x-y)*(x+y) ∧ ¬p ∣ x-y) := by
  constructor
  · intro h
    refine ⟨Int.dvd_trans h (Int.dvd_mul_left _ _), ?_⟩
    intro h'
    have k := Int.dvd_add h h'
    rw [show x+y+(x-y) = 2*x by grind] at k
    exact hx ((hp.2 _ _ k).resolve_left h2)
  · exact fun h => (hp.2 _ _ h.1).resolve_left h.2

theorem twistrank (hp : PrimeLaw p) (h2 : ¬p ∣ 2)
    {x y : Int} (hx : ¬p ∣ x) {n : Nat}
    (rank : ∀ k : Nat, p ∣ x^k-y^k ↔ tau n ∣ k) (k : Nat) :
    p ∣ x^k-(-y)^k ↔ n ∣ k := by
  rw [signpow, ←shift (n:=n) (k:=k)]
  split
  · rw [show x^k - -(y^k) = x^k+y^k by grind, signs hp h2 (divpow hp hx k),
      ←show x^(2*k)-y^(2*k)=(x^k-y^k)*(x^k+y^k) by
        rw [show 2*k=k+k by omega,Int.pow_add,Int.pow_add]; grind,
      rank,rank]
  · exact rank k

theorem exactGap (hp : PrimeLaw p) {x y : Int} {n : Nat}
    (hn : 1 < n) (rank : ∀ k : Nat, p ∣ x^k-y^k ↔ tau n ∣ k)
    (newrank : ∀ k : Nat, p ∣ x^k-(-y)^k ↔ n ∣ k) (i : Nat) :
    p^i ∣ x^n-(-y)^n ↔ p^i ∣ x^(tau n)-y^(tau n) := by
  by_cases odd : n%2=1
  · have h : tau n=2*n := by simp [tau,odd]
    have unit : ¬p ∣ x^n-y^n := by
      rw [rank,h]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [h,show 2*n=n+n by omega,Int.pow_add,Int.pow_add,signpow,if_pos odd,
      show x^n*x^n-y^n*y^n=(x^n-y^n)*(x^n- -(y^n)) by grind,cancel hp unit]
  by_cases b : n%4=2
  · have h : tau n=n/2 := by simp [tau,odd,b]
    have unit : ¬p ∣ x^(tau n)-(-y)^(tau n) := by
      rw [newrank,h]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [signpow, if_pos (show tau n%2=1 by omega)] at unit
    rw [signpow,if_neg odd,
      show x^n-y^n=(x^(tau n)- -(y^(tau n)))*(x^(tau n)-y^(tau n)) by
        conv => lhs; rw [show n=tau n+tau n by omega,Int.pow_add,Int.pow_add]
        grind,
      cancel hp unit]
  simp [signpow,tau,odd,b]

theorem transfer (hp : PrimeLaw p) (h2 : ¬p ∣ 2)
    (a b : Int) (d n r : Nat) (hd : 0 < d) (hn : 1 < n)
    (h : Witness p (a+b) (a*b) (d*tau n) r) :
    Witness p (a^d + -(b^d)) (a^d * -(b^d)) n r := by
  rw [witness_gap hp] at h ⊢
  have aux : ¬p ∣ a := by
    intro ha
    have kt := tauPos hn
    have hk : d*tau n ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have H := (h.2.1 (d*tau n)).mpr (Nat.dvd_refl _)
    have ha' : p ∣ a^(d*tau n) := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [hj,Int.pow_succ]
      exact Int.dvd_trans ha (Int.dvd_mul_left _ _)
    have hb := Int.dvd_sub ha' H
    rw [show a^(d*tau n)-(a^(d*tau n)-b^(d*tau n))=b^(d*tau n) by grind] at hb
    exact (divpow hp (show ¬p ∣ b from fun w => h.1 (Int.dvd_sub ha w)) _) hb
  have rank (j : Nat) : p ∣ (a^d)^j-(b^d)^j ↔ tau n ∣ j := by
    rw [←powerMul,←powerMul,h.2.1]
    exact ⟨Nat.dvd_of_mul_dvd_mul_left hd,Nat.mul_dvd_mul_left _⟩
  have R := twistrank hp h2 (divpow hp aux d) rank
  have E := exactGap hp hn rank R
  refine ⟨?_,R,?_⟩
  · have v := R 1
    rw [pow1,pow1] at v
    exact fun z => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (v.mp z)
  · rw [E,E,←powerMul,←powerMul]
    exact h.2.2

def HasWitness (P Q : Int) (n : Nat) : Prop :=
  ∃ p r, PrimeLaw p ∧ ¬ p ∣ 2 ∧ Witness p P Q n r

theorem tail {a b : Int} {N d n : Nat}
    (source : ∀ m, N ≤ m → HasWitness (a+b) (a*b) m)
    (hd : 0 < d) (hn : 1 < n) (h : N ≤ d*tau n) :
    HasWitness (a^d + -(b^d)) (a^d * -(b^d)) n := by
  obtain ⟨p,r,hp,h2,w⟩ := source _ h
  exact ⟨p,r,hp,h2,transfer hp h2 a b d n r hd hn w⟩

theorem allFromTwo {a b : Int} {N d : Nat}
    (source : ∀ m, N ≤ m → HasWitness (a+b) (a*b) m)
    (hd : 0 < d) (h : N ≤ d) (n : Nat) (hn : 1 < n) :
    HasWitness (a^d + -(b^d)) (a^d * -(b^d)) n :=
  tail source hd hn (Nat.le_trans h (Nat.le_mul_of_pos_right _ (tauPos hn)))

theorem allFromThree {a b : Int} {N d : Nat}
    (source : ∀ m, N ≤ m → HasWitness (a+b) (a*b) m)
    (hd : 0 < d) (h : N ≤ 3*d) (n : Nat) (hn : 2 < n) :
    HasWitness (a^d + -(b^d)) (a^d * -(b^d)) n := by
  apply tail source hd (by omega)
  rw [Nat.mul_comm]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (tauBound hn))

#print axioms transfer
#print axioms allFromTwo
#print axioms allFromThree
end SignedStride
