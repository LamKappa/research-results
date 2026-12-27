import Candidate.Offline2087.Panel

namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network Offer Price Distribution
variable {V : Type} [DecidableEq V]

def turn (L : Layers V) (R : Rotation V) (H : Rat) (t : Circle.Cell) : Layers V :=
  {L with actual := fun s v => Circle.onTime s.clock (Circle.atPhase H (R.chosen v) t)}

def forwardFlow (L : Layers V) (f : Offer.Flow V) : Prop :=
  L.slots=f.labels ∧ L.vs=f.vs ∧ f.links=Network.complete f.vs ∧
    ∀ s ∈ L.slots, ∀ e, f.X s e=collapse L.vs (L.price s) e

theorem turned {L : Layers V} (u : L.Good) (R : Rotation V) (H : Rat) (t : Circle.Cell) :
    (turn L R H t).Good :=
  ⟨u.full,u.clean,u.first,u.free,u.rank,u.nonneg,u.demand,u.sum,u.order,u.cuts⟩

abbrev Outcome (V : Type) := Tape V × Rat
def choices {L : Layers V} (u : L.Good) (R : Rotation V) (H : Rat) (t : Circle.Cell) :
    Mix (Outcome V) where
  rows := (turn L R H t).all
  weight v := v.2
  nn x m := Rat.le_of_lt
    (((turned u R H t).campaign (pre:=[]) (l:=L.slots) rfl).norm.1 x m)
  total := ((turned u R H t).campaign (pre:=[]) (l:=L.slots) rfl).norm.2

def candidate (f : Offer.Flow V) (p : Circle.Cell × Outcome V) := panel f p.2.1

theorem genuine_table {L : Layers V} (u : L.Good) {f : Offer.Flow V} (d : f.Data)
    (link : forwardFlow L f) {R : Rotation V}
    (position : ∀ v, R.chosen v∈R.positions ∧ 0≤R.chosen v ∧ R.chosen v≤f.h)
    (h : 0<f.h) {metric : Space V} (fee : f.w=fare metric) :
    f.Table R metric h (choices u R f.h) (candidate f) := by
  obtain ⟨ls,vs,edges,price⟩ := link
  have full : ∀ v, v ∈ f.vs := fun v => by rw [←vs];exact u.full _
  refine ⟨full,⟨by rw [←ls];exact u.free,by rw [edges];exact simple_edges d.clean⟩,d,fee,position,?_,?_,?_⟩
  · intro p m
    have row := ((Mix.combine_mem ..).mp m).2
    have t := ((turned u R f.h p.1).campaign (pre:=[]) (l:=L.slots) rfl).rows p.2 row
    refine ⟨t.1.clean,?_,panel_sound (L:=turn L R f.h p.1) d full ls t.1⟩
    intro id j
    rw [Offer.Flow.mem_names]
    have a := (t.1.details j).1
    exact ⟨by rw [←ls];exact a,by rw [edges];exact in_complete.mpr ⟨full _,full _⟩⟩
  · intro id j t _
    have m := (Offer.Flow.mem_names.mp j).1
    rw [←ls] at m
    have q := (turned u R f.h t).marginal (pre:=[]) (l:=L.slots) rfl m
    rw [price id.1 m]
    unfold Mix.prob Mix.avg
    apply Rat.le_trans _ q
    apply sumOn_mono
    intro v _
    change v.2 * (if decide (id ∈ v.1) then (1:Rat) else 0) ≤
      if incoming id v.1 then v.2 else 0
    unfold incoming;split <;> grind
  · intro id _ t _ hit w m
    have v := ((turned u R f.h t).campaign (pre:=[]) (l:=L.slots) rfl).rows w m
    exact v.1.none (i:=id) hit

theorem charged {L : Layers V} (u : L.Good) {f : Offer.Flow V} (d : f.Data)
    (link : forwardFlow L f) {R : Rotation V}
    (position : ∀ v, R.chosen v∈R.positions ∧ 0≤R.chosen v ∧ R.chosen v≤f.h)
    (h : 0<f.h) (w : Offer.Flow.WindowData V) (setup : f.Setup w) (shrink : f.h ≤ f.M+1/2) :
    let μ := (f.phases R h).combine (choices u R f.h)
    let boards := fun x => f.assign (candidate f x)
    ∀ start ∈ μ.rows,
      let z := f.chosenRow w μ start boards (f.offsets R)
      let g := z.2.2.1
      let m := z.2.2.2
      z.1 ∈ μ.rows ∧ Pairing g m ∧ parity (g++m) f.r f.r ∧
        sumOn (g++m) (fare w.d) ≤ Tail.cap+sumOn w.tree (fare w.d) ∧
        ∀ j<3, via w.d (w.root j) (w.root j) (Offer.Flow.tourList z.2.1 j) ≤
          Offer.Flow.due w.D (sumOn w.tree (fare w.d)) j := by
  have c := genuine_table u d link position h setup.metric
  intro μ boards x m
  exact Offer.Flow.executed d c.full setup shrink m
    (fun t k => ⟨(c.arcs _ k).2.2,rfl,rfl⟩) c.joint
end Offline2087.Channel
