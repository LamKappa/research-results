import Word3.ColumnWrite

/-!
Batched terminal invocation on real corrected columns. The stripe
hypothesis addresses only the representative rows. The conclusion writes
two contiguous answer blocks indexed by every original position and every
high label, including all repeated targets.
-/
namespace Word3.Columns
open Word3.Ram Word3.Kron Word3.Zero Word3.Zero.Low Word3.Carry Word3.Accounting

variable {x : Instance} {p d h col out ptr K s w n b κ g c k : ℕ} [NeZero p]
    {m z : Store} {q : Pattern d} {rep : Fin x.c → Fin x.c}

abbrev Cells (x : Instance) (p h : ℕ) := Fin x.c → Rank.Dig p h → Finset Pair

structure Valid (x : Instance) (b off p h K : ℕ) (q : Pattern d)
    (R : Cells x p h) : Prop where
  sub : ∀ j E, R j E ⊆ pairsAll x
  cap : ∀ j E, ((R j E).image fun t => residues p (Cell.err b off (x.C j) q t)).card ≤ K

def Present (m : Store) (col : ℕ) (x : Instance) (b off d K : ℕ)
    (rep : Fin x.c → Fin x.c) (R : Cells x p h) :=
  ∀ j E, Stripe m col (cellCount p h x.c) (cellID (rep j) E)
    (entriesOf (Cell.required x d b off K (R j E)))

def Output (m : Store) (out : ℕ) (x : Instance) (b off : ℕ) (q : Pattern d) (R : Cells x p h) :=
  ∀ j E, cellValue out (cellCount p h x.c) (cellID j E) m =
      Readback.tally x b off (x.C j) q (R j E) ∧
    (0 < m (out+cellID j E) ↔ Hits x b off q j (R j E))

def Progress (m : Store) (out k : ℕ) (x : Instance) (b off : ℕ) (q : Pattern d)
    (R : Cells x p h) :=
  ∀ j E, cellID j E < k → cellValue out (cellCount p h x.c) (cellID j E) m =
      Readback.tally x b off (x.C j) q (R j E) ∧
    (0 < m (out+cellID j E) ↔ Hits x b off q j (R j E))

def Untouched (D K total out k : ℕ) (m n : Store) :=
  ∀ i ≥ endAt D K, Outside i out k → Outside i (out+total) k → n i = m i

variable {R : Cells x p h}

theorem Present.move (hcol : Present m col x b (n^κ) d K rep R)
    (hs : Room s w (d+1) K (cellCount p h x.c) col out)
    (hi : k < cellCount p h x.c) (hf : Frame (d+1) K (cellCount p h x.c) out k m z) :
    Present z col x b (n^κ) d K rep R := by
  intro j E
  apply (hcol j E).move
  intro i hj
  rw [(required_shape _ _ _ _ _ _).2.2] at hj
  have h := hs.outside hj (cellID_lt (rep j) E)
  have hlo := hs.src
  unfold Outside at h
  exact hf _ (by omega) (by omega) (by omega)

omit [NeZero p] in
theorem RepArray.move (hrep : RepArray m ptr rep)
    (hr : RepRoom s (d+1) K x.c ptr out (cellCount p h x.c))
    (hi : k < cellCount p h x.c) (hf : Frame (d+1) K (cellCount p h x.c) out k m z) :
    RepArray z ptr rep := by
  intro j
  have hlo := hr.start
  have ho := hr.apart
  unfold Stream.Far at ho
  exact (hf _ (by omega) (by omega) (by omega)).trans (hrep _)

theorem loop_run (hx : Admissible x n κ g) (hb : 2 ≤ b) (hprime : 4*b < p)
    (hspan : 4*n^κ < b^(d+1)) (hd : d+1 ≤ c*((n+2).log2+1))
    (hs : Room s w (d+1) K (cellCount p h x.c) col out)
    (hw : Limits s w n κ b) (hwidth : (n+2)^Emit.degree 0 c (2*b-1) (2*b-1) (g+1) K ≤ w)
    (hr : RepRoom s (d+1) K x.c ptr out (cellCount p h x.c))
    (hrep : RepArray m ptr rep) (hp : m 10 = (ptr : ℤ))
    (hm : Params (d+1) b (p^h) (cellCount p h x.c) col out (carryWord q) (n^κ) n m)
    (hc : m 21 = (k : ℤ)) (hk : k ≤ cellCount p h x.c) (hfit : Fits w m)
    (hvalid : Valid x b (n^κ) p h K q R)
    (hcol : Present m col x b (n^κ) d K rep R) :
    ∃ y t, Run (x.tape n) (inputWords n) s w (.loop 21 (cell b K)) m y t ∧
      t ≤ 3+(cellTime (d+1) K (terminalTime n b c K)+4)*k ∧
      Progress y out k x b (n^κ) q R ∧
      Untouched (d+1) K (cellCount p h x.c) out k m y := by
  have hlo := hs.low_s
  have hout := hs.dst
  induction k generalizing m with
  | zero =>
    exact ⟨m,3,.stop (by omega) hc,by omega,fun _ _ h => False.elim (by omega),
      fun _ _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨j,E,he⟩ := cellID_surj (show k < cellCount p h x.c from hk)
    obtain ⟨u,t,ru,ht,hread,hex,hu,hu₀,hf,hframe⟩ :=
      cell_run hx hb hprime hspan hd hs hw hwidth hr hrep hp hm j E
        (by rwa [he]) hfit (hvalid.sub _ _) (hvalid.cap _ _) (hcol j E)
    rw [he] at hu hframe hread hex
    have hsource := hcol.move hs hk hframe
    have hrep' := hrep.move hr hk hframe
    obtain ⟨z,l,rz,hl,hans,hg⟩ := ih hrep' ((hf 10 (by decide)).trans hp) (hm.move hu₀ hf)
      hu (by omega) (ru.safe hfit) hsource
    have hrun := Run.next (by omega : 21 < s) (by omega : m 21 ≠ 0) ru rz
    refine ⟨z,_,hrun,by rw [Nat.mul_succ];omega,?_,?_⟩
    · intro a F hidx
      by_cases hv : cellID a F = k
      · obtain ⟨rfl,rfl⟩ := cellID_inj (hv.trans he.symm)
        have h₁ := hg (out+k) (by omega) (.inr le_rfl) (.inl (by omega))
        have h₂ := hg (out+cellCount p h x.c+k) (by omega) (.inr (by omega)) (.inr le_rfl)
        rw [hv,cellValue,h₁,h₂]
        exact ⟨hread,hex⟩
      · exact hans _ _ (by omega)
    · intro i hi h₁ h₂
      unfold Outside at h₁ h₂
      exact (hg _ hi (by unfold Outside;omega) (by unfold Outside;omega)).trans
        (hframe i hi (by omega) (by omega))

theorem program_run (hx : Admissible x n κ g) (hb : 2 ≤ b) (hprime : 4*b < p)
    (hspan : 4*n^κ < b^(d+1)) (hd : d+1 ≤ c*((n+2).log2+1))
    (hs : Room s w (d+1) K (cellCount p h x.c) col out)
    (hw : RegisterCap s w n κ b p h d)
    (hwidth : (n+2)^Emit.degree 0 c (2*b-1) (2*b-1) (g+1) K ≤ w)
    (hr : RepRoom s (d+1) K x.c ptr out (cellCount p h x.c))
    (hrep : RepArray m ptr rep) (hp : m 10 = (ptr : ℤ))
    (hm : Header d h col out (carryWord q) m)
    (hfit : Fits w m) (hvalid : Valid x b (n^κ) p h K q R)
    (hcol : Present m col x b (n^κ) d K rep R) :
    ∃ y t, Run (x.tape n) (inputWords n) s w (program b p κ K) m y t ∧
      t ≤ budget κ h (d+1) K (cellCount p h x.c) (terminalTime n b c K) ∧
      Fits w y ∧ Output y out x b (n^κ) q R ∧
      Untouched (d+1) K (cellCount p h x.c) out (cellCount p h x.c) m y := by
  obtain ⟨u,hr₁,hreg,hi,hu,hf⟩ := setup_run hs hw hm hfit
  have hinput : RepArray u ptr rep := fun j =>
    (hf _ (hr.start.trans (Nat.le_add_right _ _))).trans (hrep j)
  have hstripe : Present u col x b (n^κ) d K rep R :=
    fun j E => (hcol j E).move (fun _ _ => hf _ (by have := hs.src;omega))
  obtain ⟨y,l,hr₂,hl,ho,hg⟩ := loop_run hx hb hprime hspan hd hs hw.toLimits hwidth hr
    hinput (hu.trans hp) hreg hi le_rfl (hr₁.safe hfit) hvalid hstripe
  have hrun := Run.seq hr₁ hr₂
  exact ⟨y,_,hrun,by unfold budget;omega,hrun.safe hfit,
    fun j E => ho _ _ (cellID_lt j E),fun i hi ha hb => (hg _ hi ha hb).trans (hf _ hi)⟩

end Word3.Columns
