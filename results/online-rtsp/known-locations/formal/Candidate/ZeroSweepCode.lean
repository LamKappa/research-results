import Candidate.LongProgram
import Candidate.FlatPolicy
import Candidate.FinishBits
namespace OnlineRTSP.Bit
open Stack hiding Code
open Listing Enclose Deterministic Network Geo
variable {I A B : Type} {N : I → Nat} {s : I → Expr} {f g : I → A} {t : I → Bool}
variable {p h X w x y q R b H r W : I → Rat}

variable {V : I → Type} [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)]
    [fv : ∀ i, Faithful (V i)] {pool : ∀ i, List (V i)}
    {se : ∀ i, List (Ball (V i))} {a : ∀ i, Stage (V i)}
    {d d' : ∀ i, Space (V i)} {o : ∀ i, V i} {p0 : ∀ i, Ball (V i)}
    {k u : I → Rat} {π : ∀ i, V i → Rat} {path : ∀ i, Drive.Script (V i)}

variable {line : ∀ i, List (V i)}

theorem Ground.sweepAll (g : Ground N s d pool se) (z : Scan N s se a)
    (root : Calc N s o) (route : Calc N s line) (dates : Apply N s π) :
    Calc N s (fun i => lastSweep (d i) (pool i) (se i) (a i) (o i) (line i) (π i)) := by
  have jobs := g.openAll z root route
  have last : Ready N s (fun i => lastDate (pool i) (π i)) :=
    (g.vertices.data.vector dates).use.peak.same (fun _ => by rw [List.foldl_reverse];rfl)
  apply g.vertices.finishAt g.metric dates root root last
  apply jobs.flatMap
  intro z v ctx
  have blank : Calc (fun j => N j.i) z (fun j => ([] : List (V j.i))) := PT.const ctx.input .tip
  have first := Calc.ifThen v.snd.snd.snd.use v.fst.singleton blank
  exact (first.append v.snd.fst).same (fun _ => by simp [requirements,promises,centerList])

end OnlineRTSP.Bit

