import RealT4.Tables

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.AP

/-- An edge is (external name, internal key, signed weight). -/
abbrev Edge := ℕ × ℕ × ℤ
def source (e : Edge) : Left := (e.1,e.2.1,0,e.2.2)
def target (e : Edge) : Right := (e.2.1,e.1,e.2.2)

def contribution (x y : Edge) (q : Ask) :=
  if x.1=q.1 ∧ y.1=q.2 ∧ x.2.1=y.2.1 then x.2.2*y.2.2 else 0
def dot (X Y : List Edge) (q : Ask) :=
  total X (fun x => total Y (fun y => contribution x y q))
def entries (X Y : List Edge) (Q : List Ask) := Q.map (dot X Y)

theorem as_dot (X Y : List Edge) (q : Ask) :
    rawAnswer (X.map source) (Y.map target) q 0 = dot X Y q := by
  unfold rawAnswer answer dot
  simp only [total,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  simp only [source,target,wt,contribution]
  split_ifs <;> grind

theorem as_entries (X Y : List Edge) (Q : List Ask) :
    outputs 1 (X.map source) (Y.map target) Q = (entries X Y Q).map (fun z => [z]) := by
  simp [outputs,entries,List.range_succ,List.map_map,Function.comp_def,as_dot]

theorem as_ready {u : ℕ} {X Y : List Edge} {Q : List Ask}
    (hx : InputOK (lim u) X) (hy : InputOK (lim u) Y) (hq : InputOK (lim u) Q)
    (lx : X.length ≤ lim u) (ly : Y.length ≤ lim u) (lq : Q.length ≤ lim u) :
    RawOK u 1 (X.map source) (Y.map target) Q := by
  simp only [ok_list, ok_pair,ok_int,ok_nat] at hx hy hq
  refine ⟨by decide,lim_pos _,by simpa,by simpa,lq,?_,?_,hq⟩
  · intro x h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact ⟨(hx a ha).1,(hx a ha).2.1,by simp [source],(hx a ha).2.2⟩
  · intro y h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact ⟨(hy a ha).2.1,(hy a ha).1,(hy a ha).2.2⟩

def flattenOne : Code (List (List ℤ)) (List ℤ) :=
  .seq (.gate (.pair (.lit 0) .arg))
    (mapP (.gate (.head R (.diff (.lit 0) (.lit 0)))))

theorem flattenOne_runs {M : ℕ} (xs : List ℤ) :
    Runs M flattenOne (xs.map (fun x => [x])) xs (30+xs.length*40) := by
  let l := xs.map (fun x => [x])
  let p : Code (ℕ × List ℤ) ℤ := .gate (.head R (.diff (.lit 0) (.lit 0)))
  have h : ∀ x ∈ l, Runs M p (0,x) (x.headD 0) 8 := by
    intros
    exact .gate rfl (by simp [Gate.safe]) (by decide)
  have he := map_runs (f:=fun x => x.headD 0) l h
  have hu : l.map (fun x => x.headD 0) = xs := by simp [l,Function.comp_def]
  rw [hu,show l.length=xs.length by simp [l]] at he
  exact .seq (.gate rfl (by simp [Gate.safe]) (by decide : _ ≤ 5)) he (by omega)

variable {I X : Type} [Fmt X] {C : Context I X}
  {A B : I → List Edge} {Q : I → List Ask} {δ : I → ℝ}

def upper (h k : ℕ) := (h+1)*k

def uchar (C : Context I X) (k : ℕ) : Tiny C (fun i => upper (C.level i) k) :=
  ((Tiny.level C).add (Budget.const _ 1)).times (Budget.const _ k)

def shortCap (C : Context I X) (k : ℕ) : Short C (fun i => cap (upper (C.level i) k)) := by
  refine ⟨10*k+10,fun i => ?_⟩
  apply le_trans (layout _).full.le
  apply Nat.pow_le_pow_right (by decide)
  unfold depth upper;nlinarith

def dotTime (k : ℕ) (a : Budget C (fun i => (A i).length))
    (b : Budget C (fun i => (B i).length)) (q : Budget C (fun i => (Q i).length))
    (sq : Short C (fun i => (Q i).length)) : Budget C (fun i =>
      mainBound (upper (C.level i) k) (A i).length (B i).length (Q i).length 1) := by
  have hz : Tiny C (fun i => slack (Q i).length^5) :=
    ⟨(sq.k+2)*5,fun i => (Nat.pow_le_pow_left (slack_of_word _ _ (sq.le i)) 5).trans
      ((slow_pow _ _ _).le.trans (slow_bill _ _ _))⟩
  let z := (uchar C k).add (Budget.const _ 1)
  let w := ((a.add b).add (q.times hz)).add (Budget.const _ 1)
  let r := ((w.times (Budget.const C.unit 300000)).times z).times z
  exact r.down (fun i => by unfold mainBound work; apply le_of_eq;ring)

end RealT4.Circuit
