import Word3.RankIndicator

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam Partition Selector Packed CellRam
variable {p k s w a K reserve d offset n : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m : Store} {z : Frame J.dim (k+k)}

def sourceSide (k : ℕ) (right : Bool) (literal : ℕ) : List Instr :=
  [if right then .bin 0 .add (header k+36) (header k+16) else .copy 0 (header k+36),
   if right then .bin 1 .add (header k+33) (header k+16) else .copy 1 (header k+33),
   .copy 2 (if right then header k+17 else header k+16),.const 3 literal,.const 4 1]

def sideMask (k : ℕ) (right : Bool) (literal : ℕ) : Code :=
  .seq (block (sourceSide k right literal)) sweep

theorem hit_pack (x y : Dig p (k+k)) :
    hit (pack x) (pack y) = if x = y then 1 else 0 := by
  simp only [hit,packed_eq]

theorem sideMask_run (I : Store) (r : ℕ) (valid : J.Valid) (cap : J.Capacity s w K reserve)
    (ha : a ≤ J.h) (cache : J.Cache m) (ptr : J.Pointers a K m) (typed : J.typed z m)
    (right : Bool) (x : ℤ → Dig p J.dim) (v : Fin n → ℤ) (literal : Target p k)
    (size : offset+n ≤ J.total)
    (side : if right then offset = J.x.a ∧ n = J.x.b else offset = 0 ∧ n = J.x.a)
    (raw : ∀ i : Fin n, J.all ⟨offset+i.val,by change offset+i.val < J.total;omega⟩ = x (v i)) :
    ∃ out, Run I r s w (sideMask k right (pack literal)) m out (n*109+90) ∧
      (∀ i : Fin n, out (J.weights+offset+i.val) = Data.indicator x z literal (v i)) ∧
      outside m out (J.weights+offset) n := by
  have ord := cap.reg.order
  have ht := J.span_eq
  have hc := cap.all valid ha
  have hw : J.types+J.total = J.weights := rfl
  have hh : J.weights+J.total = J.recordsBase := rfl
  have hval := (pack_lt literal).le.trans cap.pow
  let vs : List ℤ := [↑(J.types+offset),↑(J.weights+offset),n,pack literal,1]
  have ok : Ready I r s w m (sourceSide k right (pack literal)) vs := by
    cases right <;> simp at side <;> obtain ⟨h0,h1⟩ := side <;>
      simp only [Ready,vs,sourceSide,Instr.value,Instr.access,Instr.dest,Op.eval,Ram.set,
        ↓reduceIte,Bool.false_eq_true,Int.natAbs_natCast] <;>
      simp [ptr.types,ptr.weights,cache.saved.a,cache.saved.b] <;> omega
  let u := after m (sourceSide k right (pack literal)) vs
  have early (j) (hj : 5 ≤ j) : u j = m j :=
    after_fixed (by cases right <;> simp [sourceSide,Fixed] <;> omega) _ _
  have regs : Line u (J.types+offset) (J.weights+offset) n (pack literal) :=
    by cases right <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  let projected (i : Fin n) := pack (project z (x (v i)))
  have read (i : Fin n) : u (J.types+offset+i.val) = ↑(projected i) := by
    rw [early _ (by omega),Nat.add_assoc]
    have h := typed ⟨offset+i.val,by omega⟩
    rw [raw] at h
    exact h
  obtain ⟨out,rr,values,frame⟩ := Selector.sweep_run I r cap.reg.short (by omega)
    (by omega) (by omega) regs projected read (fun _ => (pack_lt _).le.trans cap.pow)
  refine ⟨_,run_lift (.seq (block_run ok) rr) (by simp [sourceSide];omega),?_,
    fun _ hi he => (frame _ hi he).trans (early _ (by omega))⟩
  intro i
  rw [values i]
  exact hit_pack _ _

end Word3.Rank.Deploy.Job
