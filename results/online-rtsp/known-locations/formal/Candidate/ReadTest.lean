import Candidate.TagValue
namespace OnlineRTSP.Bit
open Stack Deterministic
variable {I J A : Type} {N : I→Nat} {s : I→Expr} {z : I→Record16} {p : I→Cash}
    {c : I→Halves} {clock : I→Rat} {a : I→Test} {loc : I→Point} {q : Index} {flag : I→Bool}

structure Check (N : I→Nat) (s : I→Expr) (z : I→Record16) (t : I→Test) : Prop where
  rows : ∃ a,∀ i,(t i).table=a
  loss : Ready N s (fun i => (t i).loss)
  useTime : Ready N s (fun i => (t i).useTime)
  cost : Ready N s (fun i => (t i).N)
  add : Ready N s (fun i => addTime (t i).entry)
  permitted : Ready N s (fun i => permit (z i) (t i).entry)
  heads : ∃ l : List Index, ∃ f : I→Point,
    Values N s f ∧ ∀ i,(t i).heads=l.map (f i)

theorem Check.single {f : I→Rat} (v : Ready N s f) :
    ∃ l : List Index, ∃ a : I→Point,
      Values N s a ∧ ∀ i,[f i]=l.map (a i) :=
  ⟨[0],fun i _ => f i,fun _ => v,fun _ => rfl⟩

theorem Board.regular {t w : I→Rat} (a : Board N s z) (W : Ready N s t) (b : Ready N s w) :
    Check N s z (fun i => regularTest (z i) (t i) (w i)) :=
  ⟨⟨ordinary,fun _ => rfl⟩,b,W,(a.R.ratSub W).ratAdd b,a.R.const 0,a.V.ratAdd a.sigma,
    Check.single (a.R.const 0)⟩

theorem Check.line (t : Check N s z a) (b : Board N s z) (k : Ready N s clock) (w : Row) :
    Ready N s (fun i => endQuote (z i) (a i) (clock i) w) := by
  have pay := (b.F.ratSub t.useTime).ratAdd t.add
  have bill := (((b.F.const w.intercept).ratMul t.cost).ratAdd
    ((b.F.const w.slope).ratMul pay)).ratSub ((b.F.const w.discount).ratMul k)
  exact ((b.R.ratSub b.F).ratAdd t.loss).ratAdd bill

theorem Check.tested (t : Check N s z a) (b : Board N s z) :
    Ready N s (fun i => passes (z i) (a i)) := by
  obtain ⟨w,eq⟩ := t.rows
  obtain ⟨ids,values,f,h⟩ := t.heads
  have sub (j : Index) (r : Row) :=
    (t.line b (f j) r).ratLe t.permitted
  have c := rigid_all b.R.input ids (fun i j => w.all
    (fun r => decide (endQuote (z i) (a i) (values i j) r≤permit (z i) (a i).entry)))
    (fun j => rigid_all b.R.input w _ (sub j))
  exact c.same (fun i => by simp only [passes,eq,h,List.all_map,Function.comp_def])

end OnlineRTSP.Bit

