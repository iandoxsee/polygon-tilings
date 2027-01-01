import DifferenceOrder
open DifferenceOrder
namespace ExponentMenu

structure Entry where
  a : Nat  -- logarithm of the prime
  e : Nat  -- exponent minus one
  k : Nat  -- choose shift t*2^k

def mass : List Entry → Nat
  | [] => 0
  | r::rs => 2^r.k + mass rs

def op (a e : Nat) (f : Word) : Word :=
  fun x => f (x+e*a) ^^ f (x+(e+1)*a)

def family (t : Nat) (r : Entry) (b : Bool) :=
  op (if b then r.a+t*2^r.k else r.a) r.e

def play (t : Nat) : List Entry → List Bool → Word → Word
  | [], _, f => f
  | r::rs, b::bs, f => play t rs bs (family t r b f)
  | _::_, [], f => f

def plus (f g : Word) : Word := fun x => f x ^^ g x

theorem linear (a e : Nat) (f g : Word) :
    op a e (plus f g) = plus (op a e f) (op a e g) := by
  funext x
  unfold op plus
  simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem plays (t : Nat) (rs : List Entry) (bs : List Bool) (f g : Word) :
    play t rs bs (plus f g) = plus (play t rs bs f) (play t rs bs g) := by
  induction rs generalizing bs f g with
  | nil => rfl
  | cons r rs ih =>
    cases bs with
    | nil => rfl
    | cons b bs => simp only [play,family,linear,ih]

def line (t x : Nat) (f : Word) : Word := fun i => f (x+t*i)
def level (t n : Nat) (f : Word) := ∀ x, Exact n (line t x f)

theorem dplus (n : Nat) (f g : Word) :
    diffPow n (plus f g) = plus (diffPow n f) (diffPow n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [diffPow,ih,diffPow,diffPow]
    funext x
    unfold diff plus
    simp only [Bool.xor_assoc,Bool.xor_left_comm]

theorem shifted (t n : Nat) (f : Word) (x u i : Nat) :
    diffPow n (line t (x+t*u) f) i = diffPow n (line t x f) (i+u) := by
  induction n generalizing i with
  | zero => simp only [diffPow,line,Nat.mul_add,←Nat.add_assoc,Nat.add_right_comm x (t*u)]
  | succ n ih =>
    simp only [diffPow,diff,ih,Nat.add_right_comm i 1 u]

theorem op_line (t a e x : Nat) (f : Word) :
    line t x (op a e f) = plus (line t (x+e*a) f) (line t (x+(e+1)*a) f) := by
  funext i
  simp only [line,op,plus,Nat.add_right_comm x (t*i)]

theorem even_flip (f : Word) (s : Nat) (h : ∀ i, diff s f i = true) (i e : Nat) :
    (f i ^^ f (i+s*e)) = decide (e%2=1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,flip h]
    cases a : f i <;> cases b : f (i+s*e) <;> simp_all <;> omega

theorem spend (t n : Nat) (r : Entry) (f : Word) (h : level t (2^r.k+n) f) :
    level t n (plus (family t r false f) (family t r true f)) := by
  intro x i
  have eq (a b : Nat) :
      (diffPow n (line t (x+b*a) f) i ^^
        diffPow n (line t (x+b*(a+t*2^r.k)) f) i) = decide (b%2=1) := by
    have hh := h (x+b*a)
    unfold Exact at hh
    rw [add,dyadic] at hh
    rw [show x+b*(a+t*2^r.k) = x+b*a+t*(2^r.k*b) by
          rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_comm b (t*2^r.k),Nat.mul_assoc t],
        shifted]
    exact even_flip _ _ hh _ _
  change diffPow n (plus (line t x (op r.a r.e f))
    (line t x (op (r.a+t*2^r.k) r.e f))) i = true
  simp only [op_line,dplus,plus]
  have a := eq r.a r.e
  have b := eq r.a (r.e+1)
  have d : decide (r.e%2=1) ≠ decide ((r.e+1)%2=1) := by simp;omega
  rw [←a,←b] at d
  revert d
  generalize diffPow n (line t (x+r.e*r.a) f) i = A
  generalize diffPow n (line t (x+(r.e+1)*r.a) f) i = B
  generalize diffPow n (line t (x+r.e*(r.a+t*2^r.k)) f) i = C
  generalize diffPow n (line t (x+(r.e+1)*(r.a+t*2^r.k)) f) i = D
  cases A <;> cases B <;> cases C <;> cases D <;> decide

theorem hit (t : Nat) (rs : List Entry) (f : Word) (h : level t (mass rs) f) (x : Nat) :
    ∃ bs, bs.length = rs.length ∧ play t rs bs f x = true := by
  induction rs generalizing f with
  | nil => exact ⟨[],rfl,by simpa [line,diffPow,play,mass] using h x 0⟩
  | cons r rs ih =>
    obtain ⟨bs,len,p⟩ := ih _ (spend t _ r f h)
    rw [plays] at p
    cases b : play t rs bs (family t r false f) x
    · exact ⟨true::bs,by simp [len],by simpa [plus,b,play] using p⟩
    exact ⟨false::bs,by simp [len],b⟩

theorem both (t k : Nat) (r : Entry) (rs : List Entry)
    (sum : mass (r::rs) = 2^k)
    (f : Word) (flip : ∀ x, f (x+t*2^k) = !f x) (x : Nat) (target : Bool) :
    ∃ bs, bs.length = (r::rs).length ∧ play t (r::rs) bs f x = target := by
  have h : level t (mass (r::rs)) f := by
    intro y
    unfold Exact
    rw [sum,dyadic]
    intro i
    simp [diff,line,Nat.mul_add,←Nat.add_assoc,flip]
  obtain ⟨bs,len,p⟩ := hit t rs _ (spend t _ r f h) x
  rw [plays] at p
  by_cases a : play t rs bs (family t r false f) x = target
  · exact ⟨false::bs,by simp [len],a⟩
  refine ⟨true::bs,by simp [len],?_⟩
  rw [play]
  unfold plus at p
  cases e : play t rs bs (family t r false f) x <;> cases target <;> simp_all

def run : List Entry → Word → Word
  | [], f => f
  | r::rs, f => run rs (op r.a r.e f)

theorem reduce (L : Nat) (rs : List Entry) (f : Word) (pf : Period L f) :
    run rs f = run (rs.map (fun r => {r with e := r.e%L})) f := by
  induction rs generalizing f with
  | nil => rfl
  | cons r rs ih =>
    have h : Period L (op r.a r.e f) := by
      intro x
      simp only [op,Nat.add_right_comm x L]
      rw [pf,pf]
    have e : op r.a r.e f = op r.a (r.e%L) f := by
      funext y
      have m (u : Nat) : f (u+r.e*r.a) = f (u+r.e%L*r.a) := by
        conv => lhs; rw [←Nat.mod_add_div r.e L,Nat.add_mul, Nat.mul_assoc,←Nat.add_assoc]
        exact period_mul pf _ _
      simp only [op,Nat.succ_mul,Nat.add_comm (r.e*r.a) r.a,
        Nat.add_comm (r.e%L*r.a) r.a,←Nat.add_assoc,m]
    rw [run,ih _ h,List.map_cons,run,e]

#print axioms both
#print axioms reduce
end ExponentMenu
