import FirstPrimes.PathCancel

namespace FirstPrimes.PathEight
open FirstPrimes.Adjacent FirstPrimes.LeafParity FirstPrimes.VanishingBridge
open FirstPrimes.FourTerm FirstPrimes.ResidueMoves FirstPrimes.TransferBits
open FirstPrimes.TripleLift FirstPrimes.MobiusParity FirstPrimes.PathCancel
open FirstPrimes.FloorBoundary FirstPrimes.UnitOrbit FirstPrimes.ExceptionalOrbit

def altQ : List ℤ → (ℤ → ℚ) → ℤ → ℚ
  | [], f, x => f x
  | p::ps, f, x => altQ ps f x - altQ ps f (p*x)

def T (k : ℕ) (ps : List ℕ) (a b : ℤ) : ℚ :=
  altQ (primes ps) (fun z => D (k/z.natAbs) a b) 1

def diff (k : ℕ) (ps : List ℕ) (f : Bool) (a : ℤ) (bs : List ℤ) : ℚ :=
  path (T k ps) f a bs - path (fun x y => T k ps x (2*y)) f a bs

variable {k : ℕ} {ps : List ℕ}

theorem linearQ {xs : List ℤ} {x : ℤ} {A : ℤ → ℤ} {B C : ℤ → ℚ} (m : ℚ)
    (h : OnCube (fun z => (A z:ℚ) = m*(B z-C z)) xs x) :
    (alt xs A x:ℚ) = m*(altQ xs B x-altQ xs C x) := by
  induction xs generalizing x with
  | nil => exact h
  | cons p xs ih =>
    obtain ⟨h0,h1⟩ := h
    rw [alt,Int.cast_sub,ih h0,ih h1,altQ,altQ]
    ring

theorem single (l : Level k ps) {a b : ℤ} (pr : Prim k a b) :
    ∃ n : ℤ, k*(T k ps a b - T k ps a (2*b)) = 2*(n:ℚ) ∧
      extendJ k ps a b = (n:Bit) := by
  have h := leaf l.odd pr
  have e : (tot k ps a b : ℚ) = k*(T k ps a b - T k ps a (2*b)) := by
    apply linearQ
    apply support l.pos (by simpa using l.dvd') (by decide) l.pos'
    intro z v hv eq
    have ez := congrArg Int.natAbs eq
    simp only [Int.natAbs_natCast,Int.natAbs_mul] at ez
    have hz : 0 < z.natAbs := Nat.pos_of_ne_zero (by
      intro he;rw [he,zero_mul] at ez;exact l.pos.ne' ez)
    rw [values l.pos h _ _ hv eq,show k/z.natAbs = v by rw [ez,Nat.mul_div_cancel_left _ hz]]
    rfl
  obtain ⟨n,hn⟩ := (TransferBits.integral l h).1
  unfold tot at e
  refine ⟨n,?_,?_⟩
  · rw [← e,hn,Int.cast_mul,Int.cast_ofNat]
  · rw [extendJ,if_pos pr,j,bit,hn,show 2*n/2=n by omega]

theorem sum (l : Level k ps) (f : Bool) (a : ℤ) (bs : List ℤ) (ok : Valid k a bs) :
    ∃ n : ℤ, k*diff k ps f a bs = 2*(n:ℚ) ∧
      path (extendJ k ps) f a bs = (n:Bit) := by
  induction bs generalizing a f with
  | nil => exact ⟨0, by simp [diff,path], by simp [path]⟩
  | cons b bs ih =>
    obtain ⟨m,hm,em⟩ := ih (!f) b ok.2.1
    have r : ∃ n : ℤ, k*(edge (T k ps) f a b - edge (fun x y => T k ps x (2*y)) f a b)
        = 2*(n:ℚ) ∧ edge (extendJ k ps) f a b = (n:Bit) := by
      cases f
      · exact single l ok.1
      · exact single l (prim_swap.mp ok.1)
    obtain ⟨n,hn,en⟩ := r
    refine ⟨n+m,?_,by rw [path,en,em,Int.cast_add]⟩
    unfold diff at *
    rw [path,path,Int.cast_add]
    linear_combination hn + hm

theorem lower (f : ℕ) (a : ℤ) (bs : List ℤ) (ok : Valid (f*k) a bs) : Valid k a bs := by
  induction bs generalizing a with
  | nil => exact dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)) ok
  | cons b bs ih =>
    exact ⟨fun p hp d => ok.1 p hp (dvd_mul_of_dvd_right d _),ih b ok.2.1,ok.2.2⟩

theorem add_path (F G : ℤ → ℤ → Bit) (f : Bool) (a : ℤ) (bs : List ℤ) :
    path (fun x y => F x y + G x y) f a bs = path F f a bs + path G f a bs := by
  induction bs generalizing f a with
  | nil => simp [path]
  | cons b bs ih =>
    rw [path,path,path,ih]
    cases f <;> simp only [edge, if_true, Bool.false_eq_true, if_false] <;> abel

theorem adjoined {d q : ℕ} [Fact q.Prime] (l : Level k ps) (up : Level (3*k) (3::ps))
    (no : ¬ 3 ∣ k) (full : Full k ps) (cover : Covers (3*k) (3::ps))
    (eq : k = d*q) (co : d.Coprime q) (big : 1 < d) (hq : 7 ≤ q)
    (sign : Invariant k ∨ Twist k d q)
    (f : Bool) (a : ℤ) (bs : List ℤ) (ok : Valid (3*k) a bs) :
    ∃ w : ℤ, (↑(3*k:ℕ):ℚ)*diff (3*k) (3::ps) f a bs = 4*(w:ℚ) := by
  have zero : extendJ (3*k) (3::ps) = fun _ _ => 0 :=
    funext (fun x => funext (ExceptionalEnd.adjoined l up no full cover eq co big hq sign x))
  obtain ⟨n,h,e⟩ := sum up f a bs ok
  have z : path (fun _ _ => (0:Bit)) f a bs = 0 := by
    clear ok e h
    induction bs generalizing f a with
    | nil => rfl
    | cons b bs ih => simp [path,ih,edge]
  rw [zero,z,eq_comm,ZMod.intCast_zmod_eq_zero_iff_dvd] at e
  obtain ⟨w,hw⟩ := e
  exact ⟨w,by rw [h,hw];norm_num;ring⟩

theorem paired (l : Level k ps) (up : Level (3*k) ps) (div : 3 ∣ k)
    (cover : Covers (3*k) ps) (full : Full (3*k) ps) (sign : Invariant (3*k))
    (f : Bool) (a : ℤ) (bs : List ℤ) (first : (↑(3*k:ℕ):ℤ) ∣ a) (ok : Valid (3*k) a bs) :
    ∃ w : ℤ, (↑(3*k:ℕ):ℚ)*(diff (3*k) ps f a bs - diff k ps f a bs) = 4*(w:ℚ) := by
  have r := rules l up cover (UnitOrbit.paired l up div cover full sign)
  have z := cancel r up.odd (dvd_mul_right _ _) f a bs first ok
  obtain ⟨m,hm,em⟩ := sum up f a bs ok
  obtain ⟨n,hn,en⟩ := sum l f a bs (lower 3 a bs ok)
  unfold compareThree at z
  rw [add_path,em,en,← Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd] at z
  norm_num at z
  obtain ⟨w,hw⟩ : (2:ℤ) ∣ m-3*n := by omega
  refine ⟨w,?_⟩
  have he := congrArg (Int.cast (R:=ℚ)) hw
  push_cast at hm he ⊢
  linear_combination hm - 3*hn + 2*he

end FirstPrimes.PathEight
