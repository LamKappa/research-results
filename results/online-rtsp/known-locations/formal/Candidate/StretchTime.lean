import Candidate.LiftStages
import Candidate.ScriptScale
import Candidate.CoreTime
import Candidate.StaticMachine
namespace OnlineRTSP.Bit
open Stack hiding Code
open Network Geo Dilation
variable {I A B : Type} {N : I → Nat} {s : I → Expr} {f g : I → A} {t : I → Bool}
variable {p h X w x y q R b H r W : I → Rat}

variable {V : I → Type} [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)]
    [fv : ∀ i, Faithful (V i)] {pool : ∀ i, List (V i)}
    {se : ∀ i, List (Ball (V i))} {a : ∀ i, Stage (V i)}
    {d d' : ∀ i, Space (V i)} {o : ∀ i, V i} {p0 : ∀ i, Ball (V i)}
    {k u : I → Rat} {π : ∀ i, V i → Rat} {path : ∀ i, Drive.Script (V i)}

omit dv fv in
theorem Apply.zoomTime (h : Apply N s π) (mul : Ready N s k) :
    Apply N s (fun i => changeClock (k i) (π i)) := by
  intro J z f x ctx a
  exact ((mul.pull f ctx).ratMul (h f x ctx a).use).calc

omit dv fv in
theorem Calc.stretchClock (val : Calc N s path) (m : Ready N s k) :
    Calc N s (fun i => Dilation.stretch (k i) (path i)) := by
  apply val.map
  intro z a ctx
  exact ((m.pull Visit.i ctx).ratMul a.fst.use).calc.pair a.snd

variable {n : I → Nat} {route : ∀ i, Drive.Script (Site (n i))}

theorem number_tick {m : Nat} (a : Drive.Tick (Site m)) :
    (a.1, if a.2.2 then tagSite a.2.1*2-1 else tagSite a.2.1*2)=flatAction (Drive.publish a) := by
  obtain ⟨t,x,b⟩ := a
  cases x <;> cases b <;> simp [Drive.publish,tagSite,flatAction,tagAct] <;> omega

theorem Calc.issue (h : Calc N s route) :
    Script N s (fun i => Drive.issue (route i)) := by
  have c := h.map (fun _ e => flatAction (Drive.publish e)) (by
    intro z v ctx
    have u := v.snd.fst.tag.mul (ctx.const 2)
    exact (v.fst.use.pair (v.snd.snd.use.ite (u.sub (ctx.const 1)) u)).calc.same
      (fun j => number_tick j.a))
  exact c.use.same (fun i => by simp only [Drive.issue,List.map_map,Function.comp_def])

end OnlineRTSP.Bit

