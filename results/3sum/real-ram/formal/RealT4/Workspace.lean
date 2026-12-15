import RealT4.PaperTime

/-! Every RAM subderivation starts and ends at a valid address. Storage
grows at most linearly with the clock including the two ports. -/
namespace RealT4.Ram
open Machine Machine.Phys

theorem Steps.endpoints {M a H p J q t d} (s : Steps M a H p J q t d) :
    Fits M H ∧ p < H.next ∧ Fits M J ∧ q < J.next := by
  induction s with
  | atom ok => exact ⟨ok.before,ok.left,ok.after,ok.result⟩
  | one _ ok h => exact ⟨h.1,h.2.1,ok.after,ok.result⟩
  | two _ _ ok h _ => exact ⟨h.1,h.2.1,ok.after,ok.result⟩
  | done f h _ => exact ⟨f,h,f,(f.links (f.links h).2).2⟩
  | next f h _ _ _ _ z => exact ⟨f,h,z.2.2⟩
  | beginLoop _ h => exact h
  | test _ _ h z | thenDo _ _ h z | keep _ _ h z | more _ _ _ h z | count _ _ h z =>
    exact ⟨h.1,h.2.1,z.2.2⟩

theorem Steps.cells {M a H p J q t d} (s : Steps M a H p J q t d) :
    J.next ≤ H.next + t := by
  induction s with
  | @atom op H i _ =>
    exact (act_shape op H i i).1.2.1.trans (Nat.add_le_add_left (by decide) _)
  | @one op _ _ _ J i _ _ _ _ h =>
    have := (act_shape op J i i).1.2.1
    unfold alu localTime; omega
  | @two op _ _ _ _ _ i K j _ _ _ _ _ _ _ h z =>
    have := (act_shape op K i j).1.2.1
    unfold alu localTime; omega
  | done => exact Nat.le_add_right _ _
  | beginLoop _ h => exact h
  | test | thenDo | keep | more | next | count =>
    simp only [arg3,stepArg,pack3,pay,pairP,emit,Heap.push,
      guard,forward,retain,advance,iterate,localTime] at *
    omega

private theorem input_cells {M l H r J p t d} (s : Ports.Read M l H r J p t d) :
    J.next ≤ H.next + t := by
  induction s <;> simp only [Heap.push,Ports.put] at * <;> omega

private theorem tape_cells {M r z n p H q J j t a}
    (s : Ports.Generate M r z n p H q J j t a) : J.next ≤ H.next + t := by
  induction s <;> simp only [Heap.push,Ports.put,Ports.sample] at * <;> omega

theorem Invoke.cells {M a d v t} (s : Invoke M a d v t) :
    d.cells ≤ t ∧ v.heap.next ≤ t := by
  obtain ⟨o,l,k,⟨h,_,_,_,u,eq,w,_⟩,⟨_,_,_,_,_,run,_⟩,rfl⟩ := s
  simp only [Ports.feed_length,List.length_nil,Nat.add_zero] at h
  have e := input_cells w
  simp only [Heap.empty] at e
  have g := run.cells
  omega

theorem FixedRun.cells {M a d v ys t} (s : FixedRun M a d v ys t) :
    d.cells + ys.length ≤ t ∧ v.heap.next ≤ t := by
  obtain ⟨_,_,r,⟨_,len,_⟩,rfl⟩ := s
  obtain ⟨h,g⟩ := r.cells
  omega

theorem RandomRun.cells {M a n d r v flips ys t} (s : RandomRun M a n d r v flips ys t) :
    1 + d.cells + ys.length ≤ t ∧ v.heap.next ≤ t := by
  obtain ⟨h,z,i,j,k,l,u,f,c,⟨_,len,_⟩,_,rfl⟩ := s
  have hn : 1 ≤ i := u.cells.1
  obtain ⟨_,_,_,hs,_,I,_,_,_,J,_,_,_,⟨_,_,ht,w,_⟩,g,_,eq,_,_,et,_⟩ := f
  simp only [Ports.feed_length,List.length_nil,Nat.add_zero] at hs
  obtain ⟨_,_,_,_,_,a,_⟩ := c
  have hi := input_cells w
  have hj := tape_cells g
  have hv := a.cells
  rw [eq] at hv
  simp only [Heap.empty,Heap.push,Ports.entrance,Ports.put,Ports.call] at hi hv et
  omega

end RealT4.Ram
