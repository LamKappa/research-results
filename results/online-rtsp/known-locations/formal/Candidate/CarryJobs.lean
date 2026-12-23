import Candidate.TimedRuns
namespace OnlineRTSP.Drive
open Network
variable {V : Type} {d : Space V} {r r' : V → Rat} {o x y z : V}
    {t u v w h : Rat} {s a b c : Script V} {l m : List V}


def carry (d : Space V) (o : V) : V → Rat → List V → Script V
  | _x,t,[] => [go t o]
  | x,t,v::l =>
    let u := t+d.d x v
    go t v::doJob u v::carry d o v u l

theorem carry_done (d : Space V) (o x : V) (t : Rat) (l : List V) :
    done (carry d o x t l)=l := by
  induction l generalizing x t with
  | nil => rfl
  | cons y l ih => exact congrArg (List.cons y) (ih ..)

theorem carry_run (o x : V) (d : Space V) (e : ∀ v ∈ l, r v ≤ t) :
    Runs d r x t (carry d o x t l) o (t+via d x o l) := by
  induction l generalizing x t with
  | nil =>
    rw [via_nil];exact move d r x o t
  | cons y l ih =>
    have q := d.pos x y
    have atV : r y ≤ t+d.d x y := by have := e y (.head _);grind
    have ready : ∀ p ∈ l, r p ≤ t+d.d x y := fun _ m => Rat.le_trans
      (e _ (.tail _ m)) (by grind)
    rw [via_step,←Rat.add_assoc]
    exact ((move d r x y t).thenRun (serve d atV)).thenRun (ih y ready)

def centerJob (o : V) (r : V → Rat) (t : Rat) :=
  if r o ≤ t then [doJob t o] else []

theorem center_run (d : Space V) (r : V → Rat) (o : V) (t : Rat) :
    Runs d r o t (centerJob o r t) o t := by
  rw [centerJob];split
  · exact serve d (by assumption)
  · exact noOp ..

theorem center_done (o : V) (r : V → Rat) (t : Rat) :
    done (centerJob o r t)=if r o ≤ t then [o] else [] := by
  rw [centerJob];split <;> rfl

theorem center_same (h0 : t ≤ h) (seen : See r r' h) (o : V) :
    centerJob o r t=centerJob o r' t := by simp only [centerJob,seen o t h0]

theorem through_append (h : Rat) (a b : Script V) :
    throughTime h (a++b) =
      if a.all (fun z => decide (z.1 ≤ h)) then throughTime h a++throughTime h b else throughTime h a := by
  induction a with
  | nil => simp [throughTime]
  | cons y a ih =>
    unfold throughTime at *
    rw [List.cons_append,List.takeWhile,List.takeWhile,List.all_cons]
    cases z : decide (y.1 ≤ h) <;> cases q : a.all (fun v => decide (v.1 ≤ h)) <;>
      simp only [q,ih,Bool.true_and,Bool.false_and,ite_true,ite_false,Bool.false_eq_true,
        List.cons_append]

theorem through_ignore (h : Rat) (a : Script V) (eq : throughTime h b=[]) :
    throughTime h (a++b)=throughTime h a := by
  rw [through_append,eq,List.append_nil];split <;> rfl

theorem through_attach (a : Script V) (eq : throughTime h b=throughTime h c) :
    throughTime h (a++b)=throughTime h (a++c) := by
  rw [through_append,through_append,eq]

end OnlineRTSP.Drive
