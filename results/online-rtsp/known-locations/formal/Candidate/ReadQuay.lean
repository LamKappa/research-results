import Candidate.DockTape
namespace OnlineRTSP.Bit
open Stack Network Geo Controller Deterministic
variable {I A : Type} {N n : I → Nat} {s : I → Expr} {m : ∀ i, MapData (n i)}
    {d : ∀ i, Data (n i)} {r : ∀ i, Calendar (n i)} {k u : I → Rat} {J : Nat}

def allCells := universe4.flatMap (fun w => (bands w).flatMap
    (fun b => b.branch.boxes b.range (roots w)))

theorem in_map {n J : Nat} {m : MapData n} (h : UnitInput m J) (sm : m.routeCost≤45/100) :
    m.leaf.1∈allCells := by
  have sorted : Ordered m.totals := pack_ordered m.nonnegative (MapData.sum_all h)
  obtain ⟨b,q,e,u,t⟩ := pickCell_spec sorted m.routeCost (Route.via_pos ..) sm
  obtain rfl := Option.some.inj (e.symm.trans (MapData.four_leaves h sm).1)
  exact List.mem_flatMap.mpr ⟨_,all4 (active m.totals),List.mem_flatMap.mpr ⟨b,u,t.1⟩⟩

theorem ViewMap.asDock (h : ViewMap N s m) (valid : ∀ i, UnitInput (m i) J)
    (sm : ∀ i,(m i).routeCost≤45/100)
    (dates : Apply N s (fun i => reveal (r i)))
    (off : ∀ i,(m i).ready J (r i)=false) :
    ReadDock N s (fun i => quay (m i) J (r i)) (fun i => reveal (r i)) J := by
  let w := fun i => quay (m i) J (r i)
  have t := h.first valid sm dates
  have v : Calc N s (fun i => (w i).loop) := t.offer.fst
  have c0 : Listed N s (fun i => (w i).launch.cell) :=
    ⟨⟨allCells,fun i => in_map (valid i) (sm i)⟩,fun f => h.leaf valid sm f⟩
  refine ⟨fun _ => rfl,fun i => ⟨_,legal_choice (valid i) (sm i) (off i)⟩,
    h.raw,h.low,h.high,h.root,t.trip.1.fst.use,t.trip.1.completed,t.trip.2,c0,?_,
    v,t.offer.snd.snd.fst,t.offer.snd.snd.snd.use,dates⟩
  have f : Apply N s (fun i => Geo.project (w i).d (w i).seeds (w i).late (w i).o) :=
    fun ⦃_ _⦄ p _ ctx a => (h.raw.pull p ctx).project (h.high.pull p ctx) (h.root.pull p ctx) a
  have active := h.raw.vertices.data.survivors h.root f t.trip.1.completed
  have cost := h.raw.balances h.high h.root active t.trip.2
  have last := h.raw.vertices.via h.root h.root v h.raw.metric
  exact clock_fields (u:=fun i => (w i).groups) (c:=fun i => (w i).launch.cell)
    t.setup t.trip.1.fst.use h.routeCost last cost

end OnlineRTSP.Bit

