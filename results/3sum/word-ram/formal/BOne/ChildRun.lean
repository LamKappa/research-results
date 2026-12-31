import BOne.ChildSpec

/-! A replay on a physically installed read-only input and an
explicitly reset child interval. The outputs are the four actual
words of every original target. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}
namespace Child
open Word3.Ram.Relocate Word3.Probe.Link
variable (A : Child κ w)

def tape (n : ℕ) (x : Instance) (i : ℕ) : ℤ :=
  if i = 0 then (gate n:ℤ) else if 9 ≤ i ∧ i < gate n then x.tape (n+2) (i-9) else 0

def initial (n : ℕ) (x : Instance) (i : Fin (A.arena n)) :=
  tape n x i.val

def fields (n : ℕ) (x : Instance) (i : Fin (4*x.c)) :=
  A.result n x i.val

variable {x : Instance} {n : ℕ} {D : Device} {m : Store}

theorem prepared (h : Fill.Installed m 0 (A.initial n x)) :
    m 0 = gate n ∧
    Replay.agrees (inputWords (n+2)) (x.tape (n+2)) (Host.line m) ∧
    Replay.agrees (A.size n) Word3.zero (view (gate n) m) := by
  have u (i : ℕ) (hi : i < A.arena n) : m i = tape n x i := by
    simpa only [initial,Nat.zero_add] using h ⟨i,hi⟩
  refine ⟨u 0 (by unfold arena gate;omega),?_,?_⟩
  · intro i hi
    unfold Host.line
    rw [u _ (by unfold arena gate;omega),tape,ite_eq_right (by omega),
      ite_eq_left (by unfold gate;omega),Nat.add_sub_cancel_left]
  · intro i hi
    unfold view
    rw [u _ (by unfold arena;omega),tape,ite_eq_right (by unfold gate;omega),
      ite_eq_right (by omega)]
    rfl

theorem execute (a : Admissible x (n+2) (κ+3) w)
    (h : Fill.Installed m 0 (A.initial n x)) (space : A.arena n ≤ D.words)
    (small : D.words ≤ D.limit) (width : limit (n+2) A.d ≤ D.limit)
    (mf : Ram.Fits D.limit m) :
    Achieves D (Host.translate A.code) m (32*A.time n)
      (fun y => Fill.Installed y (gate n) (A.fields n x)) := by
  obtain ⟨s,t,r,_,hs,ht⟩ := A.run a
  obtain ⟨start,load,clear⟩ := A.prepared h
  obtain ⟨y,run,same⟩ := Replay.replay load (r.executed.raise_cap width)
    (q:=view (gate n) m) (fun i hi => clear i (hi.trans_le hs))
  have loc : Area D (gate n) s :=
    ⟨Nat.le_add_right ..,(Nat.add_le_add_left hs _).trans space,small⟩
  have eq : gate n-9 = inputWords (n+2) := Nat.add_sub_cancel_left ..
  rw [←eq] at run
  obtain ⟨z,j,v,c,_,read,_⟩ := Host.call loc start mf run
  refine ⟨z,j,v,c.trans (Nat.mul_le_mul_left _ ht),?_⟩
  intro i
  exact (congrFun read i.val).trans (same i.val (i.isLt.trans_le r.allocated)).symm

end Child
end BOne.Single
