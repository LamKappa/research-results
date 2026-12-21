import Word3.RankPointers

namespace Word3.Rank.Deploy
open Word3.Ram Collision FieldRam
variable {p k s w : ℕ} [hp : Fact p.Prime] {J : Job p k} {m : Store}

def place (k : ℕ) : List Instr :=
  [.copy 27 (header k),.copy 30 (header k+1),.copy 33 (header k+2),
   .bin 28 .add 25 (header k+15),.bin 31 .add 28 (header k+15),.bin 26 .add 31 (header k+15),
   .bin 29 .add 26 (header k+15),.bin 32 .add 29 (header k+15),.bin 24 .add 32 (header k+15)]

theorem place_run (I : Store) (r : ℕ) (h : J.Regions s w) (hin : J.Given m)
    (f : BaseFields J m) (hlen : Lengths J m) :
    ∃ out, Run I r s w (block (place k)) m out 154 ∧ J.Directory out ∧
      out 0 = J.B ∧ out 3 = J.H ∧ ∀ i, 60 ≤ i → out i = m i := by
  let vals : List ℤ := [↑(primaries J.x.A).length,↑(primaries J.x.B).length,↑(primaries J.x.C).length,
    ↑(J.ids+J.n),↑(J.ids+2*J.n),↑J.positions,↑(J.positions+J.n),↑(J.positions+2*J.n),↑J.tmp]
  have ord := h.order
  have h₁ := h.idEnd
  have h₂ := h.posEnd
  have hN := h.rawLength
  have hA : (primaries J.x.A).length ≤ J.total :=
    (primaries_length _).trans (by unfold Job.total Raw.total;omega)
  have hB : (primaries J.x.B).length ≤ J.total :=
    (primaries_length _).trans (by unfold Job.total Raw.total;omega)
  have hC : (primaries J.x.C).length ≤ J.total :=
    (primaries_length _).trans (by unfold Job.total Raw.total;omega)
  have hstart : 60 ≤ header k := by omega
  have hrun : Ready I r s w m (place k) vals := by
    have ha := hin.1.left.1
    have hb := hin.1.right.1
    have hc := hin.1.target.1
    simp only [Ready,place,vals,Instr.access,Instr.dest,Instr.value,Op.eval,Ram.set,
      ↓reduceIte, Nat.reduceEqDiff, Int.natAbs_natCast, f.ids,ha,hb,hc,hlen.n]
    simp only [true_and,and_true]
    omega
  refine ⟨_,block_run hrun,?_,?_,?_,?_⟩
  · constructor <;> simp [after,place,vals,Instr.dest,Ram.set,f.ids,f.total,f.rows,f.dim,f.digits]
  · exact (after_fixed (by simp [place,Fixed]) _ _).trans f.origin
  · exact (after_fixed (by simp [place,Fixed]) _ _).trans f.height
  intro i hi
  exact after_fixed (by simp [place,Fixed];omega) _ _

def storeHeader (k : ℕ) : List Instr :=
  [.copy (header k+11) 45,.copy (header k+20) 0,.copy (header k+21) 25,
   .copy (header k+22) 26,.copy (header k+27) 3,.copy (header k+32) 23,
   .const 1 (reps k),.bin 1 .add 1 (header k+15),.bin 1 .add 1 (header k+15),
   .bin 1 .add 1 (header k+15),.copy (header k+23) 1,.copy (header k+28) 1,
   .bin (header k+29) .add 1 23,.bin (header k+30) .add (header k+29) 23,
   .bin (header k+31) .add (header k+30) 23]

def stableHeader (k i : ℕ) :=
  i = 0 ∨ (2 ≤ i ∧ i < header k+11) ∨ (header k+12 ≤ i ∧ i < header k+20) ∨
  (header k+24 ≤ i ∧ i < header k+27) ∨ header k+33 ≤ i

set_option maxRecDepth 4096 in
theorem header_run (I : Store) (r : ℕ) (h : J.Regions s w) (f : J.Directory m)
    (hlen : Lengths J m) (h0 : m 0 = J.B) (h3 : m 3 = J.H) :
    ∃ out, Run I r s w (block (storeHeader k)) m out 256 ∧ J.Saved out ∧
      ∀ i, stableHeader k i → out i = m i := by
  let vals : List ℤ := [J.dim,J.B,J.ids,J.positions,J.H,J.total,reps k,
    ↑(reps k+J.n),↑(reps k+2*J.n),J.O,J.O,J.O,↑(J.O+J.total),
    ↑(J.O+2*J.total),↑(J.O+3*J.total)]
  have ord := h.order
  have hi := h.re
  have ht := h.full
  have hdim := h.dimension
  have hh := h.height
  have ha := h.digitsAddr
  have hrun : Ready I r s w m (storeHeader k) vals := by
    simp only [Ready,storeHeader,vals,Instr.access,Instr.dest,Instr.value,Op.eval,Ram.set,
      ↓reduceIte,Nat.reduceEqDiff,Int.natAbs_natCast]
    simp [h0,h3, f.dimension,f.aID,f.aPos,f.stride,hlen.n]
    have dimEq : J.dim = J.d+1 := rfl
    have := h.relativeEnd
    have := h.idEnd
    have := h.posEnd
    omega
  refine ⟨_,block_run hrun,?_,?_⟩
  · constructor <;> simp [after,storeHeader,vals,Instr.dest,Ram.set,hlen.n,hlen.a,hlen.b,hlen.c]
  intro i hi
  exact after_fixed (by unfold stableHeader at hi;simp [storeHeader,Fixed];omega) _ _

end Word3.Rank.Deploy
