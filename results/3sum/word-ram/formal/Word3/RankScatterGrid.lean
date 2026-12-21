import Word3.RankScatterLoop

namespace Word3.Rank.Deploy.Scatter
open Word3.Ram DotRam Partition

structure Grid where
  n : ℕ
  step : ℕ
  width : ℕ
  offset : ℕ
  base : ℕ
  bias : ℕ
  scale : ℕ

namespace Grid
variable {s w ptr dst left i : ℕ} {m u : Store} {G : Grid}

def origin (G : Grid) (i : ℕ) := G.base + i*G.scale

structure Reg (G : Grid) (m : Store) (ptr dst left : ℕ) : Prop where
  raw : m 0 = ptr
  count : m 1 = left
  target : m 2 = dst
  jump : m 14 = G.step
  stride : m 15 = G.width
  off : m 16 = G.offset
  one : m 17 = 1
  base : m 20 = G.base
  bias : m 21 = G.bias
  scale : m 34 = G.scale
  cols : m 35 = G.n

def fetch : List Instr :=
  [.load 3 0,.bin 3 .sub 3 21,.bin 3 .mul 3 34,.bin 3 .add 20 3,.copy 4 35]

def nextRow : List Instr := [.bin 0 .add 0 17,.bin 1 .sub 1 17]

def rowCode : Code := .seq (block fetch) (.seq loop (block nextRow))
def gridCode : Code := .loop 1 rowCode

theorem fetch_run (I : Store) (r : ℕ) (hs : s ≤ w) (hptr : 60 ≤ ptr)
    (hptr' : ptr < s) (head : m ptr = ↑(G.bias+i)) (h : G.Reg m ptr dst left)
    (safe : Word3.Ram.Fits w m) (hv : G.origin i < s) :
    ∃ out, Run I r s w (block fetch) m out 86 ∧
      Row out dst (G.origin i) G.n G.step G.width G.offset ∧
      ∀ a, a < 3 ∨ 4 < a → out a = m a := by
  have hi := safe ptr
  have hc := safe 35
  rw [head,Int.natAbs_natCast] at hi
  rw [h.cols,Int.natAbs_natCast] at hc
  unfold origin at hv
  let vs : List ℤ := [↑(G.bias+i),i,↑(i*G.scale),G.origin i,G.n]
  have ok : Ready I r s w m fetch vs := by
    simp only [Ready,fetch,vs,Instr.access,Instr.value,Instr.dest,Ram.set,Op.eval,
      Nat.reduceEqDiff,↓reduceIte,h.raw,h.bias,h.scale,h.base,h.cols,head,origin,
      Int.toNat_natCast,Int.natAbs_natCast,← Int.natCast_add,← Int.natCast_mul,true_and,and_true]
    omega
  refine ⟨_,block_run ok,⟨h.target,rfl,rfl,h.jump,h.stride,h.off,h.one⟩,?_⟩
  exact fun _ hi => after_fixed (by simp [fetch,Fixed];omega) _ _

theorem row_run (I : Store) (r : ℕ) (hs : s ≤ w) (hptr : 60 ≤ ptr)
    (hptr' : ptr < s) (head : m ptr = ↑(G.bias+i)) (h : G.Reg m ptr dst (left+1))
    (safe : Word3.Ram.Fits w m) (hn : 0 < G.n) (hbase : 22 ≤ G.base)
    (hstep : G.step ≤ 1) (hw : G.offset < G.width) (hd : 60 ≤ dst)
    (he : dst+G.n*G.width ≤ s) (read : readable dst (G.origin i) G.n G.width G.step s) :
    ∃ out, Run I r s w rowCode m out (G.n*105+126) ∧
      G.Reg out (ptr+1) (dst+G.n*G.width) left ∧
      (∀ j < G.n, out (address dst G.width G.offset j) = m (G.origin i + j*G.step)) ∧
      frame m out dst G.n G.width G.offset := by
  have top : G.origin i < s := by simpa using (read 0 hn).1
  have bottom : 22 ≤ G.origin i := hbase.trans (Nat.le_add_right _ _)
  obtain ⟨u,ru,start,fu⟩ := fetch_run I r hs hptr hptr' head h safe top
  obtain ⟨v,rv,dest,values,fv,hold⟩ :=
    loop_run I r hs hw bottom (by omega) he hstep read start (ru.safe safe)
  have low (j) (hj : j < 2 ∨ 14 ≤ j ∧ j < 18 ∨ j=20 ∨ j=21) : v j = m j :=
    (hold _ hj).trans (fu _ (by omega))
  have mid (j) (hj : 22 ≤ j) (hu : j < 60) : v j = m j :=
    ((fv.outside hw).middle hj (by omega)).trans (fu _ (by omega))
  let vs : List ℤ := [↑(ptr+1),left]
  have ht := safe 1
  rw [h.count,Int.natAbs_natCast] at ht
  have ok : Ready I r s w v nextRow vs := by
    simp only [Ready,nextRow,vs,Instr.access,Instr.value,Instr.dest,Ram.set,Op.eval,
      Nat.reduceEqDiff,↓reduceIte,low 0 (by decide),low 1 (by decide),
      low 17 (by decide),h.raw,h.count,h.one,Int.natAbs_natCast,and_true]
    omega
  have fo (i) (hi : 2 ≤ i) : after v nextRow vs i = v i :=
    after_fixed (by simp [nextRow,Fixed];omega) _ _
  have run := Run.seq ru (Run.seq rv (block_run ok))
  refine ⟨_,run_lift run (by simp [nextRow];omega),⟨rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact (fo 2 (by decide)).trans dest
  · exact (fo 14 (by decide)).trans ((low _ (by decide)).trans h.jump)
  · exact (fo 15 (by decide)).trans ((low _ (by decide)).trans h.stride)
  · exact (fo 16 (by decide)).trans ((low _ (by decide)).trans h.off)
  · exact (fo 17 (by decide)).trans ((low _ (by decide)).trans h.one)
  · exact (fo 20 (by decide)).trans ((low _ (by decide)).trans h.base)
  · exact (fo 21 (by decide)).trans ((low _ (by decide)).trans h.bias)
  · exact (fo 34 (by decide)).trans ((mid _ (by decide) (by decide)).trans h.scale)
  · exact (fo 35 (by decide)).trans ((mid _ (by decide) (by decide)).trans h.cols)
  · exact fun j hj => (fo (address dst G.width G.offset j) (by unfold address;omega)).trans
      ((values _ hj).trans (fu _ (by omega)))
  exact fun _ hi hh => (fo _ (by omega)).trans ((fv _ hi hh).trans (fu _ (by omega)))

end Grid
end Word3.Rank.Deploy.Scatter
