import PairFits

/-! Recovering the position counts before and after the arithmetic reduction.
The raw last block includes its left endpoint. For a positive phase this
adds one bit at the cutoff, which multiplies a zero column.
-/
namespace FirstPrimes.PairSpan.Mass
open Finset
variable {m h k q j a n y : ℕ}

def hit (h m j i : ℕ) : Bit :=
  if i.Coprime h then (if i%m=j then 1 else 0) else 0

def through (h m j n : ℕ) : Bit := ∑ i ∈ range (n+1), hit h m j i

def selected (h q k m j : ℕ) : Bit :=
  ∑ i ∈ range (k+1), if i.Coprime (h*q) then (if q*i%m=j then 1 else 0) else 0

def endpoint (h q k m j : ℕ) : Bit :=
  if q ≡ 1 [MOD 2*h] then hit h m j (k/q) else 0

def last (h q k : ℕ) :=
  if q ≡ 1 [MOD 2*h] then k%(2*h) else 2*h-1-k%(2*h)

theorem hit_congr (mh : m ∣ h) {i x : ℕ} (e : i ≡ x [MOD h]) :
    hit h m j i = hit h m j x := by
  simp only [hit,Nat.coprime_iff_gcd_eq_one,e.gcd_eq,show i%m=x%m from e.of_dvd mh]

theorem periodic_hit (mh : m ∣ h) (q j i : ℕ) :
    hit h m j (q*(i+h)) = hit h m j (q*i) := by
  apply hit_congr mh
  exact (show i+h ≡ i [MOD h] from Nat.add_mod_right _ _).mul_left q

theorem open_congr (f : ℕ → Bit) (step : ∀ i, f (i+h) = f i)
    (e : n ≡ y [MOD 2*h]) : ∑ i ∈ range n, f i = ∑ i ∈ range y, f i := by
  have red (b : ℕ) : ∑ i ∈ range b, f i = ∑ i ∈ range (b%(2*h)), f i := by
    conv_lhs => arg 1; rw [← Nat.mod_add_div b (2*h)]
    rw [sum_range_add,full_period f step,add_zero]
  rw [red n,red y,show n%(2*h)=y%(2*h) from e]

theorem reflect (hh : 1<h) (mh : m ∣ h) (neg : q+1 ≡ 0 [MOD 2*h])
    (e : n+y ≡ 0 [MOD 2*h]) :
    ∑ i ∈ range n, hit h m j (q*i) = through h m j y := by
  have per := full_period (fun i => hit h m j (q*i)) (periodic_hit mh q j) 0 ((n+y)/(2*h))
  rw [Nat.mul_div_cancel' (Nat.modEq_zero_iff_dvd.mp e),sum_range_add] at per
  simp only [zero_add] at per
  have rev : (∑ i ∈ range y, hit h m j (q*(n+i))) =
      ∑ i ∈ range y, hit h m j (i+1) := by
    apply sum_nbij (fun i => y-1-i)
    · intro i hi
      rw [mem_range] at hi ⊢
      omega
    · intro i hi l hl eq
      have := mem_range.mp hi
      have := mem_range.mp hl
      dsimp at eq
      omega
    · intro i hi
      have := mem_range.mp hi
      exact ⟨y-1-i,mem_range.mpr (by omega),by dsimp;omega⟩
    · intro i hi
      have := mem_range.mp hi
      apply hit_congr mh
      apply Nat.ModEq.of_dvd (dvd_mul_left h 2)
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n+i))
      have pow := neg.mul_right (n+i)
      rw [add_mul,one_mul,zero_mul] at pow
      rw [show y-1-i+1+(n+i)=n+y by omega]
      exact pow.trans e.symm
  have z : hit h m j 0=0 := by simp [hit,show h≠1 by omega]
  rw [through,sum_range_succ',z,add_zero,← rev]
  exact (show ∀ u v : Bit, u+v=0 → u=v by decide) _ _ per

theorem negative (ph : Phase h q) (np : ¬q ≡ 1 [MOD 2*h]) : q+1 ≡ 0 [MOD 2*h] := by
  rcases ph with ⟨c,hc⟩|⟨c,hc⟩
  · exact (np (by rw [hc];exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (2*h) c)).add_right 1)).elim
  · exact Nat.modEq_zero_iff_dvd.mpr ⟨c,hc⟩

theorem before (hh : 1<h) (mh : m ∣ h) (ph : Phase h q) :
    (∑ i ∈ range (q*(k/q)), hit h m j (q*i)) =
      through h m j (k/q) + endpoint h q k m j := by
  unfold endpoint
  split
  · rename_i pos
    have step (i : ℕ) : hit h m j (i+h) = hit h m j i :=
      hit_congr mh (Nat.add_mod_right _ _)
    have id (i : ℕ) : hit h m j (q*i) = hit h m j i := by
      apply hit_congr mh
      simpa using (pos.of_dvd (dvd_mul_left h 2)).mul_right i
    have er : q*(k/q) ≡ (k/q) [MOD 2*h] := by simpa using pos.mul_right (k/q)
    simp only [id,open_congr _ step er,through,sum_range_succ,add_assoc,twice,add_zero]
  · rename_i np
    have neg := negative ph np
    rw [add_zero]
    apply reflect hh mh neg
    simpa [add_mul] using neg.mul_right (k/q)

theorem whole (hh : 1<h) (mh : m ∣ h) (ph : Phase h q) :
    (∑ i ∈ range (k+1), hit h m j (q*i)) = through h m j (last h q k) := by
  unfold last
  split
  · rename_i pos
    have step (i : ℕ) : hit h m j (i+h) = hit h m j i :=
      hit_congr mh (Nat.add_mod_right _ _)
    have id (i : ℕ) : hit h m j (q*i) = hit h m j i := by
      apply hit_congr mh
      simpa using (pos.of_dvd (dvd_mul_left h 2)).mul_right i
    simp only [id,through]
    exact open_congr _ step ((Nat.mod_modEq k (2*h)).symm.add_right 1)
  · rename_i np
    have neg := negative ph np
    apply reflect hh mh neg
    have lt := Nat.mod_lt k (by omega : 0<2*h)
    have e := ((Nat.mod_modEq k (2*h)).symm.add_right 1).add_right (2*h-1-k%(2*h))
    rw [show k%(2*h)+1+(2*h-1-k%(2*h))=2*h by omega] at e
    exact e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))

theorem qc (ph : Phase h q) : q.Coprime h := by
  have he := (square ph (dvd_refl h)).gcd_eq
  rw [Nat.gcd_one_left] at he
  exact Nat.Coprime.of_dvd_left (dvd_mul_left q q) he

theorem coprime_hit (ph : Phase h q) (i : ℕ) : (q*i).Coprime h ↔ i.Coprime h :=
  Nat.coprime_mul_iff_left.trans (and_iff_right (qc ph))

/-- Even before removing multiples of q, the first q-blocks have the
same counts as an initial prefix at the smaller scale, up to the endpoint. -/
theorem corrected_through (hh : 1<h) (mh : m ∣ h) (ph : Phase h q) :
    counts h q k m j + endpoint h q k m j =
      through h m j (last h q k) + through h m j (k/q) := by
  have eq := whole (k:=k) (j:=j) hh mh ph
  have len : k+1=q*(k/q)+(k%q+1) := by have := Nat.mod_add_div k q;omega
  conv_lhs at eq => arg 1; rw [len]
  rw [sum_range_add,before hh mh ph] at eq
  have tail : (∑ i ∈ range (k%q+1), hit h m j (q*(q*(k/q)+i))) = counts h q k m j := by
    simp only [hit,coprime_hit ph]
    rw [← sum_filter, sum_boole]
    rfl
  rw [tail] at eq
  rw [← eq]
  linear_combination -twice (through h m j (k/q))

theorem multiples (mh : m ∣ h) (ph : Phase h q) (pq : 0<q) :
    (∑ i ∈ (range (k+1)).filter (fun i => q ∣ i), hit h m j (q*i)) =
       through h m j (k/q) := by
  unfold through
  symm
  apply sum_nbij (fun i => q*i)
  · intro i hi
    have a := Nat.le_div_iff_mul_le pq |>.mp (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [mul_comm] at a
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),dvd_mul_right _ _⟩
  · intro i hi l hl e
    exact Nat.eq_of_mul_eq_mul_left pq e
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact ⟨i/q,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp h1)))),Nat.mul_div_cancel' h2⟩
  · intro i _
    symm
    apply hit_congr mh
    simpa [mul_assoc] using (square ph (dvd_refl h)).mul_right i

theorem selected_through (hh : 1<h) (mh : m ∣ h) (ph : Phase h q) (pq : q.Prime) :
    selected h q k m j =
      through h m j (last h q k) + through h m j (k/q) := by
  rw [← whole hh mh ph,← multiples mh ph pq.pos,selected,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have he : i.Coprime q ↔ ¬q ∣ i := Nat.coprime_comm.trans pq.coprime_iff_not_dvd
  simp only [Nat.coprime_mul_iff_right,he,hit,coprime_hit ph]
  by_cases hq : q ∣ i <;> simp [hq,twice]

theorem selected_counts (hh : 1<h) (mh : m ∣ h) (ph : Phase h q) (pq : q.Prime) :
    selected h q k m j = counts h q k m j + endpoint h q k m j := by
  rw [selected_through hh mh ph pq,corrected_through hh mh ph]

/-- Sum of the adjusted vector over all positions, for any modulus m>0. -/
theorem selected_mass (pm : 0<m) :
    (∑ j ∈ range m, selected h q k m j) =
      ((range (k+1)).filter (fun i => i.Coprime (h*q))).card := by
  unfold selected
  rw [sum_comm,← sum_boole]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.Coprime (h*q)
  · simp [sum_ite_eq,Nat.mod_lt _ pm]
  · simp [hi]

theorem counts_mass (hh : 1<h) (pm : 0<m) (mh : m ∣ h) (ph : Phase h q) (pq : q.Prime) :
    (∑ j ∈ range m, (counts h q k m j + endpoint h q k m j)) =
      ((range (k+1)).filter (fun i => i.Coprime (h*q))).card := by
  simp only [← selected_counts hh mh ph pq,selected_mass pm]

/-- The discrepancy between the tail and the adjusted prefix is invisible
to every tested floor row, since the bit at j=a always multiplies zero. -/
theorem endpoint_zero {d u : ℕ} (hd : 1<d) (hu : 1<u) (co : u.Coprime d)
    (dm : d ∣ m) (cj : j.Coprime m) :
    (entry ((k/q)%m) j (d,u) : Bit) * endpoint h q k m j = 0 := by
  unfold endpoint hit
  split_ifs with _ _ e
  · rw [ends hd hu co (cj.of_dvd_right dm) (.inl e.symm),zero_mul]
  all_goals exact mul_zero _

theorem fits_iff {p s l : ℕ} (hh : 1<h) (mh : p*s ∣ h) (ph : Phase h q) (pq : q.Prime) :
    Fits p s ((k/q)%(p*s)) l (selected h q k (p*s)) ↔
      Fits p s ((k/q)%(p*s)) l (counts h q k (p*s)) := by
  unfold Fits
  apply forall_congr'
  rintro ⟨d,u⟩
  apply forall_congr'
  intro mem
  obtain ⟨hd,lt,hu,cu⟩ := Recognition.test_mem.mp mem
  have dm : d ∣ p*s := by
    rcases hd with rfl|rfl|rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact dvd_refl _
  apply iff_of_eq
  congr 1
  apply sum_congr rfl
  intro j _
  split
  · rename_i cj
    rw [selected_counts hh mh ph pq,mul_add,endpoint_zero (by omega) hu cu dm cj,add_zero]
  · rfl


theorem selected_zero (mh : m ∣ h) (ph : Phase h q) (bad : ¬ j.Coprime m) :
    selected h q k m j = 0 := by
  apply sum_eq_zero
  intro i _
  split
  · rename_i co
    split
    · rename_i hit
      exfalso
      apply bad
      have cp := (qc ph).mul_left (Nat.coprime_mul_iff_right.mp co).1
      rw [← hit]
      exact (Nat.mod_modEq (q*i) m).gcd_eq.trans (cp.of_dvd_right mh)
    · rfl
  · rfl

/-- In particular every selected vector, restricted to its unit columns,
has the same total parity. -/
theorem unit_mass (pm : 0<m) (mh : m ∣ h) (ph : Phase h q) :
    (∑ j ∈ (range m).filter (fun j => j.Coprime m), selected h q k m j) =
      ((range (k+1)).filter (fun i => i.Coprime (h*q))).card := by
  rw [sum_filter,← selected_mass pm]
  apply sum_congr rfl
  intro j _
  split
  · rfl
  · exact (selected_zero mh ph (by assumption)).symm

/-- Arithmetic coherence across divisors. Projection by summing each fiber
recovers the smaller level exactly, with the same original cutoff k. -/
theorem project {d : ℕ} (pm : 0<m) (dm : d ∣ m) :
    (∑ i ∈ (range m).filter (fun i => i%d=j), selected h q k m i) =
      selected h q k d j := by
  unfold selected
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  by_cases cl : l.Coprime (h*q)
  · simp only [if_pos cl,sum_ite_eq,mem_filter,mem_range,Nat.mod_lt _ pm,true_and,
      Nat.mod_mod_of_dvd _ dm]
  · simp only [if_neg cl,sum_const_zero]

#print axioms selected_through
#print axioms selected_counts
#print axioms counts_mass
#print axioms fits_iff
#print axioms unit_mass
#print axioms project

/-- A total-parity condition by itself cannot improve the unstructured
floor test when a unit endpoint is present. It is possible to set that
parity arbitrarily without changing any output of the matrix. -/
theorem free_mass {p s : ℕ} (lt : j<p*s) (cop : j.Coprime (p*s))
    (e : j=a ∨ j=a+1) (X : ℕ → Bit) (b : Bit) :
    ∃ Y : ℕ → Bit,
      (∑ i ∈ (range (p*s)).filter (fun i => i.Coprime (p*s)), Y i) = b ∧
      ∀ t ∈ tests p s,
        Recognition.floorRows (p*s) a Y t.1 t.2 =
        Recognition.floorRows (p*s) a X t.1 t.2 := by
  let I := (range (p*s)).filter (fun i => i.Coprime (p*s))
  let delta := b - ∑ i ∈ I, X i
  let Y (i : ℕ) : Bit := X i + if i=j then delta else 0
  refine ⟨Y,?_,?_⟩
  · have mem : j ∈ I := mem_filter.mpr ⟨mem_range.mpr lt,cop⟩
    change (∑ i ∈ I, Y i)=b
    simp only [Y,sum_add_distrib,sum_ite_eq',if_pos mem,delta]
    ring
  · rintro ⟨d,u⟩ t
    obtain ⟨hd,dl,ul,cu⟩ := Recognition.test_mem.mp t
    have dm : d ∣ p*s := by
      rcases hd with rfl|rfl|rfl
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _
      · exact dvd_refl _
    apply sum_congr rfl
    intro i _
    by_cases eq : i=j
    · subst i
      simp [ends (by omega : 1<d) ul cu (cop.of_dvd_right dm) e]
    · simp [Y,eq]

theorem fit_with_mass {p s l : ℕ} (lt : j<p*s) (cop : j.Coprime (p*s))
    (e : j=a ∨ j=a+1) (X : ℕ → Bit) (fit : Fits p s a l X) (b : Bit) :
    ∃ Y : ℕ → Bit, Fits p s a l Y ∧
      (∑ i ∈ (range (p*s)).filter (fun i => i.Coprime (p*s)), Y i) = b := by
  obtain ⟨Y,h,f⟩ := free_mass lt cop e X b
  exact ⟨Y,fun t ht => (f t ht).trans (fit t ht),h⟩

/-- At h=15, q=31, k=31 the singleton final block is the excluded
multiple q. Forgetting the correction would give the wrong parity. -/
theorem endpoint_example :
    counts 15 31 31 15 1 = 1 ∧ selected 15 31 31 15 1 = 0 := by decide +kernel

#print axioms free_mass
#print axioms fit_with_mass
#print axioms endpoint_example
end FirstPrimes.PairSpan.Mass
