import Word3.RankColumn

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam CellRam Scatter Collision Packed
variable {p k a s w K reserve : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m : Store}

abbrev targetPtr (J : Job p k) := J.positions+2*J.n

def columnSetup (k : ℕ) (t : Column p k) : List Instr :=
  [.copy 0 32,.copy 1 33,.copy 2 (header k+35),.const 14 (t.elim 0 (fun _ => 1)),
   .const 15 (stride p k),.const 16 (col t),.const 17 1,
   .bin 21 .add (header k+16) (header k+17),
   t.elim (.bin 20 .add (header k+36) 21) (fun _ => .copy 20 (header k+42)),
   t.elim (.const 34 1) (fun _ => .copy 34 (header k+37)),.copy 35 (header k+24)]

def columnCode (k : ℕ) (t : Column p k) : Code :=
  .seq (block (columnSetup k t)) Grid.gridCode

def columnTime (J : Job p k) (a : ℕ) := J.targets*(p^a*105+130)+192

set_option maxRecDepth 4096 in
theorem columnSetup_run (I : Store) (r : ℕ) (valid : J.Valid)
    (cap : J.Capacity s w K reserve) (ha : a ≤ J.h)
    (cache : J.Cache m) (ptr : J.Pointers a K m)
    (height : m (header k+24) = ↑(p^a)) (t : Column p k) :
    ∃ out, Run I r s w (block (columnSetup k t)) m out 188 ∧
      (J.grid a K t).Reg out J.targetPtr J.recordsBase J.targets ∧
      ∀ i, (5 ≤ i ∧ i < 14) ∨ (22 ≤ i ∧ i < 34) ∨ 35 < i → out i = m i := by
  have ord := cap.reg.order
  have hh := J.span_eq
  have extent := cap.reg.posEnd
  have hs := cap.all valid ha
  have ht : J.types+J.total = J.weights := rfl
  have hn : J.total = J.x.a+J.x.b+J.x.c := rfl
  have hraw : m 32 = J.targetPtr := cache.directory.cPos
  have hcount : m 33 = J.targets := cache.directory.cCount
  have hb : J.targets ≤ J.n := (primaries_length _).trans valid.admissible.lengthC
  have hp₀ : J.targetPtr ≤ J.tmp := by unfold targetPtr;omega
  have hw := cap.strideWord
  have hw' := (col_lt t).le.trans hw
  have hp₁ := cap.height
  have hp₂ := (Nat.pow_le_pow_right hp.out.pos ha).trans hp₁
  let G := J.grid a K t
  let vs : List ℤ := [J.targetPtr,J.targets,J.recordsBase,G.step,stride p k,col t,1,
    ↑(J.x.a+J.x.b),G.base,G.scale,↑(p^a)]
  have ok : Ready I r s w m (columnSetup k t) vs := by
    cases t <;> simp only [Ready,columnSetup,vs,Instr.value,Instr.access,Instr.dest,
      Op.eval,Ram.set,Option.elim,G,grid,Nat.reduceEqDiff,↓reduceIte,Int.natAbs_natCast] <;>
      simp [cache.saved.a,cache.saved.b,hraw,hcount,ptr.cell,ptr.site,ptr.stride,ptr.types,
        height] <;> omega
  refine ⟨_,block_run ok,?_,?_⟩
  · cases t <;> constructor <;> rfl
  intro i hi
  exact after_fixed (by cases t <;> simp [columnSetup,Fixed] <;> omega) _ _

end Word3.Rank.Deploy.Job
