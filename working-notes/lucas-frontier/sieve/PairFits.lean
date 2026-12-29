import PairRecognition

/-! Exact recognition specialized to the executable test Fits.
Labels l are ordinary and their inverse has prescribed residue d modulo s. -/
namespace FirstPrimes.PairSpan.Recognition
open Finset
variable {p s c d i k l u r m a : ℕ}

theorem h_inv (hp : 1<p) (e : c*i ≡ 1 [MOD p]) :
    (high p (inv p i) : Bit) = H p c := by
  have g := inv_unique hp (Nat.mod_lt _ (by omega : 0<p))
    (((Nat.mod_modEq c p).mul_right i).trans e)
  simp [g,H,high]

theorem piece_ordinary (ll : l ∈ U m) (hp : 1<p) {b w : ℕ} (div : m/r=b)
    (e : c*(b*l) ≡ 1 [MOD p]) (f : w*u ≡ 1 [MOD p]) :
    (piece m l r u p : Bit) = H p (c*w) + H p c := by
  obtain ⟨nz,lt⟩ := rangeU.mp ll
  have g : c*w*(b*l*u) ≡ 1 [MOD p] := by
    rw [show c*w*(b*l*u)=c*(b*l)*(w*u) by ring]
    simpa using e.mul f
  simp only [piece,show (l==0)=false from beq_eq_false_iff_ne.mpr nz,
    show (l==m)=false from beq_eq_false_iff_ne.mpr lt.ne,
    Bool.false_or,Bool.false_and,Bool.false_eq_true,↓reduceIte,div,Nat.cast_add]
  rw [h_inv hp g,h_inv hp e]

theorem target_low (ll : l ∈ U m) (hp : 1<p) (co : s.Coprime p)
    (div : m/p=s) (cl : c*l ≡ 1 [MOD p]) (ui : i.Coprime p) :
    (piece m l p i p : Bit) = low p s c i := by
  have e : z p s c*(s*l) ≡ 1 [MOD p] := by
    rw [z,show c*inv p s*(s*l)=c*l*(inv p s*s) by ring]
    simpa using cl.mul (inv_spec hp co).2
  exact piece_ordinary ll hp div e (inv_spec hp ui).2

theorem target_top (ll : l ∈ U (p*s)) (hp : 1<p) (hs : 1<s)
    (cl : c*l ≡ 1 [MOD p*s]) (ui : i.Coprime (p*s)) :
    (target p s l (p*s,i) : Bit) = sig p s (c*inv (p*s) i) + sig p s c := by
  have hm := hp.trans_le (Nat.le_mul_of_pos_right p (by omega : 0<s))
  have div := Nat.div_self (show 0<p*s by omega)
  have e : c*(1*l) ≡ 1 [MOD p*s] := by simpa using cl
  have f := (inv_spec hm ui).2
  simp only [target,beq_self_eq_true,↓reduceIte,Nat.cast_add]
  rw [piece_ordinary ll hp div (e.of_dvd (dvd_mul_right p s)) (f.of_dvd (dvd_mul_right p s)),
    piece_ordinary ll hs div (e.of_dvd (dvd_mul_left s p)) (f.of_dvd (dvd_mul_left s p)),
    piece_ordinary ll hm div e f,sig,sig]
  ring

def floorRows (m a : ℕ) (X : ℕ → Bit) (r u : ℕ) :=
  ∑ j ∈ range m, if j.gcd m = 1 then (entry a j (r,u) : Bit)*X j else 0

theorem floor_one (m a : ℕ) (X : ℕ → Bit) (r : ℕ) : floorRows m a X r 1=0 := by
  apply sum_eq_zero
  intro j _
  split
  · simp only [entry,Nat.sub_self,zero_mul,zero_add,one_mul,Nat.cast_add]
    rw [show ((a/r:ℕ):Bit) + ((j/r:ℕ):Bit) + ((j/r:ℕ):Bit) + ((a/r:ℕ):Bit) =
      (((a/r:ℕ):Bit)+((a/r:ℕ):Bit)) + (((j/r:ℕ):Bit)+((j/r:ℕ):Bit)) by ring,twice,twice]
    simp
  · rfl

theorem test_mem : (r,u) ∈ tests p s ↔
    (r=p ∨ r=s ∨ r=p*s) ∧ u<r ∧ 1<u ∧ u.Coprime r := by
  simp [tests,Nat.Coprime]
  grind

theorem full_fits (ll : l ∈ U (p*s)) {X : ℕ → Bit} (fit : Fits p s a l X)
    (hr : r=p ∨ r=s ∨ r=p*s) (hu : u ∈ U r) (cu : u.Coprime r) :
    floorRows (p*s) a X r u = (target p s l (r,u) : Bit) := by
  obtain ⟨nz,lt⟩ := rangeU.mp hu
  by_cases one : u=1
  · subst u
    have sw (v : ℕ) : (piece (p*s) l r 1 v : Bit)=0 := by
      obtain ⟨lz,ll'⟩ := rangeU.mp ll
      simp [piece,lz,ll'.ne,twice]
    rw [floor_one,target]
    dsimp
    split <;> simp only [Nat.cast_add,sw,add_zero]
  exact fit (r,u) (test_mem.mpr ⟨hr,lt,by omega,cu⟩)

def floorTop (co : p.Coprime s) (a : ℕ) (X : ℕ → Bit) (i k : ℕ) :=
  floorRows (p*s) a X (p*s) (grid co i k % (p*s))

theorem grid_unit (pp : p.Prime) (sp : s.Prime) (co : p.Coprime s)
    (hi : i ∈ U p) (hk : k ∈ U s) : (grid co i k).Coprime (p*s) := by
  have e := (Nat.chineseRemainder co i k).property
  exact (coEq pp.one_lt (unit pp hi) e.1).mul_right (coEq sp.one_lt (unit sp hk) e.2)

theorem grid_all (co : p.Coprime s) (u : ℕ) :
    grid co (u%p) (u%s) ≡ u [MOD p*s] := by
  have e := (Nat.chineseRemainder co (u%p) (u%s)).property
  exact (Nat.modEq_and_modEq_iff_modEq_mul co).mp
    ⟨e.1.trans (Nat.mod_modEq _ _),e.2.trans (Nat.mod_modEq _ _)⟩

theorem grid_cond (pp : p.Prime) (sp : s.Prime) (co : p.Coprime s)
    (ll : l ∈ U (p*s)) (cl : c*l ≡ 1 [MOD p*s]) (a : ℕ) (X : ℕ → Bit) :
    Fits p s a l X ↔
    (∀ i ∈ U p, floorRows (p*s) a X p i = low p s c i) ∧
    (∀ k ∈ U s, floorRows (p*s) a X s k = low s p c k) ∧
    (∀ i ∈ U p, ∀ k ∈ U s, floorTop co a X i k=top co c i k+sig p s c) := by
  have hp := pp.one_lt
  have hs := sp.one_lt
  have mh : p<p*s := by simpa using Nat.mul_lt_mul_of_pos_left hs pp.pos
  have mh' : s<p*s := by simpa using Nat.mul_lt_mul_of_pos_right hp sp.pos
  have hm := hp.trans mh
  have first (i) (ci : i.Coprime p) : (target p s l (p,i) : Bit) = low p s c i := by
    simp only [target,show (p==p*s)=false from beq_eq_false_iff_ne.mpr mh.ne,
      Bool.false_eq_true,↓reduceIte]
    exact target_low ll hp co.symm (Nat.mul_div_cancel_left s pp.pos)
      (cl.of_dvd (dvd_mul_right p s)) ci
  have second (k) (ck : k.Coprime s) : (target p s l (s,k) : Bit) = low s p c k := by
    simp only [target,show (s==p*s)=false from beq_eq_false_iff_ne.mpr mh'.ne,
      Bool.false_eq_true,↓reduceIte]
    exact target_low ll hs co (Nat.mul_div_cancel p sp.pos)
      (cl.of_dvd (dvd_mul_left s p)) ck
  constructor
  · intro fit
    refine ⟨?_,?_,?_⟩
    · intro i hi
      exact (full_fits ll fit (.inl rfl) hi (unit pp hi)).trans (first i (unit pp hi))
    · intro k hk
      exact (full_fits ll fit (.inr (.inl rfl)) hk (unit sp hk)).trans (second k (unit sp hk))
    · intro i hi k hk
      have cg := grid_unit pp sp co hi hk
      have cg' := coEq hm cg (Nat.mod_modEq _ _)
      rw [floorTop,full_fits ll fit (.inr (.inr rfl)) (resU hm cg) cg',
        target_top ll hp hs cl cg',inv_congr hm cg (Nat.mod_modEq _ _).symm]
      rfl
  · rintro ⟨f,g,h⟩ ⟨r,u⟩ mem
    obtain ⟨hr,lt,lo,cu⟩ := test_mem.mp mem
    change floorRows _ _ _ r u = _
    have hu : u ∈ U r := rangeU.mpr ⟨by omega,lt⟩
    rcases hr with rfl|rfl|rfl
    · rw [f _ hu,first _ cu]
    · rw [g _ hu,second _ cu]
    · have ep := Nat.Coprime.of_dvd_right (dvd_mul_right p s) cu
      have es := Nat.Coprime.of_dvd_right (dvd_mul_left s p) cu
      have e := h _ (resU hp ep) _ (resU hs es)
      have eq : grid co (u%p) (u%s) % (p*s) = u :=
        (show _ = u%(p*s) from grid_all co u).trans (Nat.mod_eq_of_lt lt)
      rw [target_top ll hp hs cl cu]
      rwa [floorTop,eq,top,inv_congr hm cu (grid_all co u).symm] at e

/-- Characterize solvability for the actual floor matrix at fixed cutoff
and fixed inverse residue d modulo s, with the residue modulo p freely varying.
The label is the least positive representative of an ordinary cofactor. -/
theorem fits_iff (pp : p.Prime) (sp : s.Prime) (op : Odd p) (os : Odd s)
    (lt : p<s) (co : p.Coprime s) (ud : d.Coprime s) (a : ℕ) (X : ℕ → Bit) :
    (∃ l, 0<l ∧ l<p*s ∧ l.Coprime (p*s) ∧ inv (p*s) l ≡ d [MOD s] ∧ Fits p s a l X) ↔
    recognized p s d (floorRows (p*s) a X p) (floorRows (p*s) a X s) (floorTop co a X) := by
  have hm := pp.one_lt.trans_le (Nat.le_mul_of_pos_right p sp.pos)
  rw [← recognition_iff pp sp op os lt co ud]
  constructor
  · rintro ⟨l,lz,ll,cl,ed,fit⟩
    have hi := coInv hm cl
    exact ⟨inv (p*s) l,Nat.Coprime.of_dvd_right (dvd_mul_right p s) hi,
      Nat.Coprime.of_dvd_right (dvd_mul_left s p) hi,ed,
      (grid_cond pp sp co (rangeU.mpr ⟨lz.ne',ll⟩) (inv_spec hm cl).2 a X).mp fit⟩
  · rintro ⟨c,cp,cs,cd,eq⟩
    have cc := cp.mul_right cs
    let l := inv (p*s) c
    have cl : l.Coprime (p*s) := coInv hm cc
    have ll : l<p*s := (inv_spec hm cc).1
    have lz : l%(p*s) ≠ 0 := nonzero_res hm cl
    rw [Nat.mod_eq_of_lt ll] at lz
    have ic : inv (p*s) l ≡ c [MOD p*s] :=
      Nat.ModEq.cancel_right_of_coprime cl.symm ((inv_spec hm cl).2.trans (idInv hm cc).symm)
    exact ⟨l,by omega,ll,cl,(ic.of_dvd (dvd_mul_left s p)).trans cd,
      (grid_cond pp sp co (rangeU.mpr ⟨lz,ll⟩) (idInv hm cc) a X).mpr eq⟩

#print axioms fits_iff
end FirstPrimes.PairSpan.Recognition
