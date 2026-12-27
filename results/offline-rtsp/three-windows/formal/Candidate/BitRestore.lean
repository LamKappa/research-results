import Candidate.BitTrim
namespace OnlineRTSP.Bit
open Stack

def blockAction (x : Nat) (t : Rat) (i : Nat) :=
  [(t,(i+1)*2),(t,i*2+1),(t,x*2)]

theorem together_eq {k : Nat} (x : Site k) (t : Rat) (l : List (Fin k)) :
    (l.map Fin.val).flatMap (blockAction (tagSite x) t) = entries (serveTogether x t l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.flatMap_cons,ih];rfl

variable {I : Type} {n m : I → Nat} {s : I → Expr} {d : ∀ i, Data (m i)}
    {r : ∀ i, Calendar (m i)} {t : I → Rat}
    {w : ∀ i, Log (size (d i))}

theorem Access.block (h : Access n s m d r) {x : ∀ i, Site (size (d i))}
    (a : Ready n s (fun i => tagSite (x i))) (b : Ready n s t) :
    Script n s (fun i =>
      serveTogether (expandSite (d i) (x i)) (t i) (OnlineRTSP.cluster (d i) (x i))) := by
  have old := h.expand a
  have z : Ready n s (fun i => ((OnlineRTSP.cluster (d i) (x i)).map Fin.val).flatMap
      (blockAction (tagSite (expandSite (d i) (x i))) (t i))) := by
    apply (h.cluster a).values.flatMap
    intro code item q
    have j := old.inMap q
    have time := b.inMap q
    have go := time.pair ((item.add (j.const 1)).mul (j.const 2))
    have serve := time.pair ((item.mul (j.const 2)).add (j.const 1))
    have back := time.pair (j.mul (j.const 2))
    exact go.cons (serve.cons (back.cons (go.nil _)))
  exact z.same (a':=fun i => entries
    (serveTogether (expandSite (d i) (x i)) (t i) (OnlineRTSP.cluster (d i) (x i))))
    (fun _ => together_eq ..)

theorem Access.explodeOne (h : Access n s m d r)
    {e : ∀ i, Record (Act (size (d i)))} (a : Ready n s (fun i => flatAction (e i))) :
    Ready n s (fun i => entries (explodeRecord (d i) (e i))) := by
  apply a.action (fun i action => entries (explodeRecord (d i) action))
  · intro J z p y ctx b f
    have v := (h.pull p ctx).expand f
    exact (b.pair (v.mul (v.const 2))).cons (b.nil _)
  · intro J z p y ctx b f
    exact ((h.pull p ctx).block f.toSite b).values

theorem Access.explode (h : Access n s m d r) (code : Script n s w) :
    Script n s (fun i => OnlineRTSP.explode (d i) (w i)) := by
  have seq := code.list.transform (fun i v => entries (explodeRecord (d i) v))
    (fun a ctx => (h.pull Visit.i ctx).explodeOne a)
  apply seq.values.flatten.same
  intro i
  simp only [OnlineRTSP.explode,entries,List.flatMap_def,List.map_flatten,List.map_map,Function.comp_def]

theorem Access.home (h : Access n s m d r) (a : Ready n s t) :
    Script n s (fun i => homeBlock (d i) (r i) (t i)) := by
  have depot : Ready n s (fun i => tagSite (none : Site (size (d i)))) := a.const 0
  have b := a.ratMax (h.latest depot)
  have more := h.block depot b
  exact (b.pair (b.const 0)).cons more.values

theorem Access.restore (h : Access n s m d r) (valid : ∀ i, Valid (r i)) (code : Script n s w) :
    Script n s (fun i => restored (d i) (r i) (w i)) :=
  (h.explode code).join (h.home ((h.reduce valid).makespan code))

theorem Access.merge (h : Access n s m d r) (valid : ∀ i, Valid (r i)) (code : Script n s w) :
    Script n s (fun i => restored (d i) (r i) (shortened (reduced (d i)) (w i))) :=
  h.restore valid ((h.reduce valid).shorten code)

end OnlineRTSP.Bit
