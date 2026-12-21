import Word3.RankSideReady

/-! Re-run the finite bucket pass on the accepted ordinal, then move
the temporary IDs into their original descriptor's permanent span.
The constant multiplier and descriptor index are the only parameters
in this instruction tree. -/

namespace Word3.Rank.Deploy
open Word3.Ram Partition DotRam
variable {A : Type} {s w t j p d h l h' l' k base : ℕ} {m : Store} {S : Shared}
variable {R : Side A} {D : Descriptor}

def pointers (p t : ℕ) : List Instr :=
  [.copy 0 24,.const 1 p,.bin 1 .mul (t+2) 1,.bin 1 .add 1 1,.bin 0 .add 0 1,
   .bin 0 .add 0 (t+2),.const 1 0,.copy 2 t,.copy 3 (t+2)]

def transfer (p t : ℕ) : Code := .seq (block (pointers p t)) (line false)

theorem pointers_run (I : Store) (r : ℕ) (hs : s ≤ w) (hp : p ≤ w)
    (layout : Shape S D p t s) (mem : Placed m S D t) :
    ∃ out, Run I r s w (block (pointers p t)) m out 154 ∧
      out 0 = ↑(outBase (S.tmp+D.len) p D.len) ∧ out 1 = 0 ∧ out 2 = D.tags ∧
      out 3 = D.len ∧ ∀ i, 5 ≤ i → out i = m i := by
  have ha := layout.header
  have hb := layout.headerEnd
  have hc := layout.capacity
  have hd := layout.tagsEnd
  unfold endAt outBase at hc
  let vs : List ℤ := [S.tmp,p,↑(D.len*p),↑(2*(D.len*p)),↑(S.tmp+2*(D.len*p)),
    ↑(S.tmp+D.len+2*(D.len*p)),0,D.tags,D.len]
  have ok : Ready I r s w m (pointers p t) vs := by
    simp only [Ready,pointers,vs,Instr.access,Instr.dest,Instr.value,Op.eval,Ram.set,
      show t ≠ 0 by omega, show t ≠ 1 by omega,show t+2 ≠ 0 by omega,
      show t+2 ≠ 1 by omega,show t+2 ≠ 2 by omega,↓reduceIte,Nat.reduceEqDiff,
      mem.tmp,mem.tags,mem.len,Int.natAbs_natCast,← Nat.cast_mul,true_and,and_true]
    omega
  refine ⟨_,block_run ok,?_,?_,?_,?_,?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
  exact fun i hi => after_fixed (by simp [pointers,Fixed];omega) _ _

variable [DecidableEq A] [Fact p.Prime]
variable {P : Plan p d h l} {Q : Plan p d h' l'} {x : A → Dig p d} {row : Row p d}

theorem transfer_run (I : Store) (r : ℕ) (hs : s ≤ w) (hp : p ≤ w)
    (layout : Shape S R.loc p t s) (mem : Placed m S R.loc t)
    {labels : A → ℕ} (keys : Codes R.items.toFinset (Q.full ∘ x) labels R.items.length)
    (xs : data m (resultAt S R p) R.items labels) :
    ∃ out time, Run I r s w (transfer p t) m out time ∧
      time ≤ R.loc.len*139+175 ∧ KeyMap out R.items (Q.full ∘ x) R.loc.tags ∧
      outside m out R.loc.tags R.loc.len := by
  have ht := layout.tags
  have he := layout.tagsEnd
  have hl := R.length
  have hs₁ : S.tmp ≤ resultAt S R p := by unfold resultAt outBase;omega
  have hs₂ : resultAt S R p + R.loc.len ≤ s := layout.capacity
  obtain ⟨v,rv,h0,h1,h2,h3,keep⟩ := pointers_run I r hs hp layout mem
  have copy (i) (hi : i < R.loc.len) :
      Allowed false (v (resultAt S R p+i)) (v (R.loc.tags+i)) 0 w := by
    let a : Fin R.items.length := ⟨i,by omega⟩
    have hv : v (resultAt S R p+i) = ↑(labels (R.items.get a)) :=
      (keep _ (by omega)).trans (xs a)
    have hk := keys.bound (R.items.get a) (List.mem_toFinset.mpr (List.get_mem _ _))
    rw [hv]
    have hw : (↑(labels (R.items.get a)) : ℤ).natAbs ≤ w := read_nat (by omega)
    exact ⟨hw,by simp,by simp,by simpa only [mix,Bool.false_eq_true,↓reduceIte,Nat.cast_zero,add_zero] using hw⟩
  obtain ⟨u,time,rr,hc,read,frame⟩ := line_run I r hs (a := resultAt S R p)
    (c := 0) (by omega) hs₂ ht (by omega) (by omega) h0 h1 h2 h3 copy
  refine ⟨_,_,.seq rv rr,by omega,⟨labels,keys,?_⟩,fun i hi hj =>
    (frame _ hi hj).trans (keep _ (by omega))⟩
  intro a
  rw [read _ (by omega),keep _ (by omega),xs a]
  simp [mix]

def commit (p t : ℕ) : Code :=
  Raw.next (.const 0 0) (.seq (sideCode p t) (transfer p t))

def commitTicks (p n : ℕ) := sideTicks p n+n*139+193

theorem commit_run (I : Store) (r : ℕ)
    (receipt : BinData.Conditions S R P x base t k s w)
    (seen : BinData.ResidentInput m S R x row base t j)
    (hj : m 6 = j) (hbase : rowBase S j + S.stride ≤ S.tmp) (href : P.Refines Q row) :
    ∃ out time, Run I r s w (commit p t) m out time ∧ time ≤ commitTicks p R.loc.len ∧
      KeyMap out R.items (Q.full ∘ x) R.loc.tags ∧ preserve m out ∧
      (∀ i, 22 ≤ i → i < S.tmp → i < R.loc.tags ∨ R.loc.tags+R.loc.len ≤ i → out i = m i) := by
  let u := set m 0 0
  have layout := receipt.descriptor
  have hlen := layout.temp
  have ht := layout.words
  have ra : Run I r s w (.atom (.const 0 0)) m u 16 :=
    atom_value (i := .const 0 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
  have fixed (i) (hi : 5 ≤ i) : u i = m i := set_ne _ _ (by omega)
  have mem := seen.resident.move layout (show Ranges m u S 0 from fun _ hi _ => fixed _ (by omega))
  have hr := layout.matrix
  have entry (i) (hi : i ∈ R.items) :
      u (rowBase S j+R.pos i) = ↑(row (x i)).val :=
    (fixed _ (by unfold rowBase;omega)).trans (seen.entry i hi)
  obtain ⟨v,labels,rv,_,keys,data,keep,guard⟩ :=
    side_run I r receipt.word receipt.prime layout mem ((fixed 6 (by decide)).trans hj)
      (acc := 0) (by simp [u]) (by simpa using receipt.square) hbase receipt.pos
      href receipt.keys entry
  obtain ⟨out,t,rr,ct,hk,frame⟩ := transfer_run I r receipt.word receipt.prime layout
    (mem.placed.move layout guard) keys data
  refine ⟨_,_,.seq ra (.seq rv rr),by unfold commitTicks;omega,hk,?_,?_⟩
  · exact fun i hi hu => (frame.keep layout.tags i hi hu).trans
      ((keep i hi hu).trans (fixed _ hi))
  exact fun i hi hu hh => (frame.middle hi hh).trans
    ((guard _ hi (Or.inl hu)).trans (fixed _ (by omega)))

end Word3.Rank.Deploy
