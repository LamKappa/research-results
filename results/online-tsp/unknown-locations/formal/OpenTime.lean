import OpenPath

namespace UnknownLocations.Checkpoint
open OnlineRTSP.Stack OnlineRTSP.Bit OnlineRTSP.Network

instance nodeCodec {A : List Job} : Codec (Node A) := ⟨fun u => encode u.val⟩
instance nodeFaith {A : List Job} : Faithful (Node A) :=
  ⟨fun e => Subtype.ext (Faithful.inj (A:=Job) e)⟩

variable {I : Type} {n : I → Nat} {s : I → Expr} {A T : I → List Job} {v : I → Job}

theorem node_data {l : ∀ i, List (Node (A i))} :
    Calc n s l ↔ Ready n s (fun i => (l i).map Subtype.val) := by
  have e (i) : encode ((l i).map Subtype.val) = encode (l i) := by
    change chain (((l i).map Subtype.val).map encode) = _
    rw [List.map_map];rfl
  unfold Calc Ready
  simp only [e]

theorem plan_time (m : ∀ i, Calendar (A i)) (hv : ∀ i, v i ∈ depot::A i) (sub : ∀ i, T i ⊆ A i)
    (jobs : Ready n s A) (x : Ready n s v) (need : Ready n s T) :
    Ready n s (fun i => plan (m i) (hv i) (sub i)) := by
  let vs := fun i => (depot::A i).attach
  have pool : Pool n s vs := by
    refine ⟨node_data.mpr ?_, fun _ => List.mem_attach _⟩
    simp only [vs,List.attach_map_subtype_val]
    exact (jobs.const depot).cons jobs
  have start : Calc n s (fun i => (⟨v i,hv i⟩ : Node (A i))) := x
  have root : Calc n s (fun i => source (A i)) := x.const depot
  have d : Apply n s (fun i => fare (space (m i))) := by
    intro J z p a ctx e
    have l : Ready (fun j => n (p j)) z (fun j => (a j).1.val) := e.fst
    have r : Ready (fun j => n (p j)) z (fun j => (a j).2.val) := e.snd
    exact Cost.distance l r
  have ts : Calc n s (fun i => inside (sub i)) :=
    node_data.mpr (by simp only [mapped];exact need)
  have tree := pool.spanning pool.data root d
  have pair := pool.repair pool.data root d ((start.pair root).cons tree)
  exact node_data.mp (ts.record (pool.euler start (tree.append pair)))

#print axioms plan_time
end UnknownLocations.Checkpoint
