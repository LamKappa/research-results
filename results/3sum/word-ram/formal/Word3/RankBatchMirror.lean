import Word3.RankBatchLayout

/-! Snapshot and restore the contiguous span from the header to the
start of the fixed shift matrix. This covers all temporary trial label
changes, the cleared flag slots, and the private loop controls. -/

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam Partition
variable {p k a s w K reserve : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m u v : Store}

def fromSide (J : Job p k) (back : Bool) := if back then J.tmp else header k
def toSide (J : Job p k) (back : Bool) := if back then header k else J.tmp

def headerCopy (k : ℕ) (back : Bool) : List Instr :=
  [.const 1 (header k),.bin 3 .sub (header k+13) 1,
   if back then .copy 0 24 else .copy 0 1,
   if back then .copy 2 1 else .copy 2 24,.const 1 0]

def mirrorCode (k : ℕ) (back : Bool) : Code :=
  .seq (block (headerCopy k back)) (line false)

def mirrorTime (J : Job p k) := J.span*139+107

theorem Capacity.span_limit (cap : J.Capacity s w K reserve) : J.types ≤ s := by
  have := cap.placed
  have hb := J.base_eq
  unfold scratchEnd at this
  unfold recordsBase weights at hb
  omega

theorem mirror_run (I : Store) (r : ℕ) (cap : J.Capacity s w K reserve) (back : Bool)
    (safe : Word3.Ram.Fits w m) (hm : m (header k+13) = J.M) (ht : m 24 = J.tmp) :
    ∃ out t, Run I r s w (mirrorCode k back) m out t ∧ t ≤ J.mirrorTime ∧
      (∀ i < J.span, out (J.toSide back+i) = m (J.fromSide back+i)) ∧
      outside m out (J.toSide back) J.span := by
  have ord := cap.reg.order
  have hh := J.span_eq
  have hc := cap.span_limit
  have hsrc : 22 ≤ J.fromSide back ∧ J.fromSide back+J.span ≤ s := by
    unfold fromSide
    split <;> omega
  have hdst : 22 ≤ J.toSide back ∧ J.toSide back+J.span ≤ s := by
    unfold toSide
    split <;> omega
  have dis : J.fromSide back+J.span ≤ J.toSide back ∨ J.toSide back+J.span ≤ J.fromSide back := by
    unfold fromSide toSide
    split <;> omega
  let vs : List ℤ := [header k,J.span,J.fromSide back,J.toSide back,0]
  have ok : Ready I r s w m (headerCopy k back) vs := by
    cases back <;> simp only [Ready,headerCopy,vs,fromSide,toSide,Instr.value,Instr.access,
      Instr.dest,Op.eval,Ram.set,show header k+13 ≠ 1 by omega,Nat.reduceEqDiff,
      Bool.false_eq_true,↓reduceIte,hm,ht,Int.natAbs_natCast,Int.natAbs_zero,true_and,and_true] <;>
      omega
  let u := after m (headerCopy k back) vs
  have keep (i) (hi : 5 ≤ i) : u i = m i :=
    after_fixed (by cases back <;> simp [headerCopy,Fixed] <;> omega) _ _
  have h0 : u 0 = J.fromSide back := by cases back <;> rfl
  have h1 : u 1 = ↑(0:ℕ) := by cases back <;> rfl
  have h2 : u 2 = J.toSide back := by cases back <;> rfl
  have h3 : u 3 = J.span := by cases back <;> rfl
  have hw := (block_run ok).safe safe
  have allowed (i) (_hi : i < J.span) :
      Allowed false (u (J.fromSide back+i)) (u (J.toSide back+i)) 0 w :=
    ⟨hw _,by simp,by simp,by simpa only [mix,Bool.false_eq_true,↓reduceIte,Nat.cast_zero,add_zero] using (hw (J.fromSide back+i))⟩
  obtain ⟨out,t,rr,cost,read,frame⟩ := line_run I r cap.reg.short hsrc.1 hsrc.2
    hdst.1 hdst.2 dis h0 h1 h2 h3 allowed
  refine ⟨_,_,.seq (block_run ok) rr,?_,?_,fun _ hi he =>
    (frame _ hi he).trans (keep _ (by omega))⟩
  · unfold mirrorTime
    simp only [headerCopy,List.length_cons,List.length_nil]
    omega
  intro i hi
  rw [read i hi,keep (J.fromSide back+i) (by omega)]
  simp [mix]

def mirror (J : Job p k) (m u : Store) :=
  ∀ i < J.span, u (J.tmp+i) = m (header k+i)

def sides (J : Job p k) (m u : Store) :=
  Partition.preserve m u ∧ ∀ i, J.static i → i < header k ∨ J.M ≤ i → u i = m i

structure Snap (J : Job p k) (m u : Store) : Prop where
  copy : J.mirror m u
  control : J.sides m u

theorem Snap.move (h : J.Snap m u) (keep : J.intact u v)
    (data : ∀ j, J.tmp ≤ j → j < J.types → v j = u j) : J.Snap m v := by
  have := J.span_eq
  exact ⟨fun _ hi => (data _ (by omega) (by omega)).trans (h.copy _ hi),
    h.control.1.trans keep.1,fun _ hi hu => (keep.2 _ hi).trans (h.control.2 _ hi hu)⟩

end Word3.Rank.Deploy.Job
