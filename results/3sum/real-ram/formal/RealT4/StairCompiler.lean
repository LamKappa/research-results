import RealT4.Reports

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Board RealT4.Ordered
variable {I X : Type} [Fmt X] {C : Context I X} {g : I → Grid}
  {c : I → ℝ} {s : I → Pt} {cs : I → Block}

def Eval.realEq {x y : I → ℝ} (a : Eval C x) (b : Eval C y) :
    Eval C (fun i => decide (x i=y i)) :=
  ((a.le b).and (b.le a)).change (fun _ => by simp [le_antisymm_iff])

def View.top (v : View C g) : Eval C (fun i => Board.top (g i)) :=
  let n := v.d.sub (C.const 1)
  n.both n

def View.active (v : View C g) (x : Eval C s) :
    Eval C (fun i => decide (Board.active (g i) (s i))) :=
  ((x.left.lt v.m).and ((C.const 0).lt x.right)).change (fun _ => by apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true,decide_eq_true_eq]; rfl)

def View.blockAt (v : View C g) (x : Eval C s) :
    Eval C (fun i => Board.blockAt (g i) (s i)) :=
  ((v.active x).branch (x.left.both (x.right.sub (C.const 1))) (View.pointZero C)).change
    (fun _ => by simp [Board.blockAt,Board.bot])

def View.corner (v : View C g) (x : Eval C s) :
    Eval C (fun i => Board.corner (g i) (s i)) :=
  v.value (v.blockAt x) ((v.d.sub (C.const 1)).both (C.const 0))

def View.stepPath (v : View C g) (x : Eval C s) (t : Eval C c) :
    Eval C (fun i => Board.stepPath (g i) (c i) (s i)) :=
  ((v.active x).branch (((v.corner x).less t).branch ((x.left.add (C.const 1)).both x.right)
    (x.left.both (x.right.sub (C.const 1)))) x).change (fun _ => by simp [Board.stepPath])

def View.path (v : View C g) (t : Eval C.unit c) (p : ∀ i, OrderedGrid (g i))
    (cost : Budget C (fun i => 2*blocks (g i))) :
    Eval C (fun i => Board.path (g i) (c i)) := by
  let f := (C.const 2).mul v.m
  let run := fun i => Board.trace (g i) (c i)
  let k := v.m.bounded.k
  have hs : ∀ i, ∀ j < 2*blocks (g i), InputOK (words (C.level i) k) (run i j) := by
    intro i j _
    obtain ⟨h₁,h₂,_,h₃,_⟩ := trace_good (p i) (c i) j
    have ht := v.m.bounded.le i
    refine ⟨⟨h₁.trans ht,h₂.trans ht⟩,(ok_list _).mpr ?_⟩
    intro d hd
    obtain ⟨a,b⟩ := h₃ d hd
    exact ⟨a.le.trans ht,b.le.trans ht⟩
  let stable : StateOK C (fun i => 2*blocks (g i)) run := ⟨k,hs⟩
  let D := f.rounds stable (fun _ => 0)
  let view := v.pull D (fun j => j.val.1) (fun _ => rfl) D.unit.use.left
  let goal := Eval.unitUse (C:=C) t D (fun j => j.val.1) (fun _ => rfl) D.use.left
  let cur := D.use.right.right
  let nxt := (view.stepPath cur.left goal).both ((view.blockAt cur.left).cons cur.right)
  let init := ((C.const 0).both v.m).both (C.nil Pt)
  exact (f.serial run stable init cost nxt).right

def Device.requests (v : Device C g) (csEval : Eval C cs)
    (p : ∀ i, OrderedGrid (g i))
    (b : Budget C (fun i => (cs i).length*(2*Board.blocks (g i)+1))) :
    Batch C (fun i => Board.requests (g i) (cs i)) := by
  let r := fun i => 2*Board.blocks (g i)
  let D := csEval.iterCtx r
  let vv := v.toView.pull D (fun j => j.val.1) (fun _ => rfl) D.unit.use.left
  let localPath := vv.path D.unit.use.right.left (fun j => p j.val.1) (Budget.base D)
  let row := fun i (a : Item) => (Board.path (g i) a.1).map (fun z => (a,z))
  let cost : Budget D (fun j => (Board.path (g j.val.1) j.val.2.1).length) :=
    (Budget.base D).down (fun j => (path_len (p _) _).le)
  let body := localPath.map cost (fun j z => (j.val.2,z))
    (localPath.items.use.left.right.both localPath.items.use.right)
  let groups := csEval.mapWork r b row body
  let tiny := b.down (b:=fun i => ((cs i).map (row i)).length) (by
    intro i; rw [List.length_map];exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  let many := b.down (b:=fun i => (Board.requests (g i) (cs i)).length)
    (fun i => by rw [request_length (p i)];exact Nat.mul_le_mul_left _ (Nat.le_succ _))
  have eq : ∀ i, ((cs i).map (row i)).flatten=Board.requests (g i) (cs i) := by
    intro i
    unfold Board.requests
    rw [List.flatMap_def]
  let result := groups.flatten tiny (many.down (fun i => (congrArg List.length (eq i)).le))
  exact ⟨result.change eq,many⟩

end RealT4.Circuit
