import Candidate.Offline2087.Labels
namespace Offline2087.Offer
open OnlineRTSP OnlineRTSP.Network Payment Price
open Circle (Cell mid atPhase)

structure Rotation (V : Type) where
  positions : List Rat
  chosen : V → Rat

namespace Flow
variable {V : Type} [DecidableEq V] {W : Type}
    (f : Flow V) (d : Space V) (rot : Rotation V)

def mesh := Circle.boardCuts f.h rot.positions f.labels
def phases (h : 0 < f.h) := Circle.random f.h h (f.mesh rot)
def offsets (r : Cell × W) (v : V) := Circle.rear (atPhase f.h (rot.chosen v) r.1)
def test (sel : Cell × W → BranchRow V) (id : ArcId V) : Event (Cell × W) where
  arc w := (f.assign (sel w)).sourceArc f.vs d f.r id
  incoming w := decide (id ∈ (sel w).arcs)
  rear w := f.offsets rot w (orient id).2

structure Table (f : Flow V) (rot : Rotation V) (d : Space V) (h : 0<f.h)
    (mix : Cell → Mix W) (rows : Cell × W → BranchRow V) : Prop where
  full : ∀ v, v ∈ f.vs
  clean : f.labels.Nodup ∧ f.links.Nodup
  data : f.Data
  length : f.w=fare d
  position : ∀ v, rot.chosen v ∈ rot.positions ∧ 0 ≤ rot.chosen v ∧ rot.chosen v ≤ f.h
  arcs : ∀ u ∈ ((f.phases rot h).combine mix).rows,
    (rows u).arcs.Nodup ∧ (rows u).arcs ⊆ f.names ∧ (f.assign (rows u)).Sound
  edge : ∀ id ∈ f.names, ∀ t ∈ (f.phases rot h).rows,
    (mix t).prob (fun y => decide (id ∈ (rows (t,y)).arcs)) ≤ f.X id.1 id.2.1/2
  arrived : ∀ id ∈ f.names, ∀ t ∈ (f.phases rot h).rows,
    Circle.onTime id.1.clock (atPhase f.h (rot.chosen (orient id).2) t)=true →
      ∀ y ∈ (mix t).rows, id ∉ (rows (t,y)).arcs

variable {f d rot} {h : 0<f.h} {mix : Cell → Mix W} {rows : Cell × W → BranchRow V}

theorem Table.event (a : f.Table rot d h mix rows) {id : ArcId V} (k : id ∈ f.names) :
    (f.test d rot rows id).Marginal ((f.phases rot h).combine mix)
      (f.ref d id) f.h id.1.clock (f.X id.1 id.2.1) := by
  obtain ⟨u,v⟩ := mem_names.mp k
  obtain ⟨z,p₀,p₁⟩ := a.position (orient id).2
  have small : Tail.a ≤ f.h := by
    have e : Tail.a ≤ 36/25 := by decide +kernel
    exact Rat.le_trans e (Rat.le_of_lt a.data.big)
  have key := Circle.label_in (H:=f.h) z u
  have e := Circle.events (h:=h) p₁ p₀ (a.data.phase _ u).left small key mix
    ((f.test d rot rows id).incoming) (a.edge id k)
    (fun t m c y n => decide_eq_false (a.arrived id k t m c y n)) id.1.tag
  refine ⟨reference a.data a.full d id u,?_,?_,fun _ => ?_⟩
  · intro w m member
    have q : id ∈ (rows w).arcs := of_decide_eq_true member
    have home : (f.assign (rows w)).root f.r=true := decide_eq_true a.data.home
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩,
      Board.sound_arc (a.arcs w m).2.2 a.full d home q⟩
  · exact e.1
  · exact e.2

theorem Table.link_pair (a : f.Table rot d h mix rows) (s : Slot) (x : s ∈ f.labels)
    (e : Edge V) (y : e ∈ f.links) :
    f.tagPair s e ((f.phases rot h).combine mix)
      (f.test d rot rows (s,e,true)) (f.test d rot rows (s,e,false)) := by
  have price : (f.ref d (s,e,true)).cost=f.w e := by
    rw [a.length];exact d.symm ..
  refine ⟨_,_,two_directions a.data a.full d s x e,rfl,rfl,rfl,price,?_,?_⟩
  · exact a.event (id:=(s,e,true)) (mem_names.mpr ⟨x,y⟩)
  · exact a.event (id:=(s,e,false)) (mem_names.mpr ⟨x,y⟩)

theorem Table.invoice (a : f.Table rot d h mix rows)
    (w : Cell × W) (m : w ∈ ((f.phases rot h).combine mix).rows) :
    f.bill d (f.assign (rows w)) (f.offsets rot w) =
    sumOn f.labels (fun s => sumOn f.links
      (fun e => (f.test d rot rows (s,e,true)).payment w+(f.test d rot rows (s,e,false)).payment w)) := by
  let q := (rows w).arcs
  let use := fun i => decide (i ∈ q)
  let c := (f.assign (rows w)).offer f.vs d f.r (f.offsets rot w)
  obtain ⟨nd,s,_⟩ := a.arcs w m
  have clean := names_clean f a.clean.1 a.clean.2
  have p : q.Perm (f.names.filter use) := by
    apply (List.perm_ext_iff_of_nodup nd (clean.filter _)).mpr;intro i
    simp only [List.mem_filter,use,decide_eq_true_eq]
    exact ⟨fun m => ⟨s m,m⟩,And.right⟩
  have cost (v : ArcId V) :
      Join.chooseOn use c v = (f.test d rot rows v).payment w := by rfl
  change sumOn q c=_
  rw [sum_perm p,Join.sum_mask,Join.bill,sumOn_congr _ (fun i _ => cost i),names,sum_flat]
  apply sumOn_congr;intro i _
  rw [sum_flat]
  apply sumOn_congr;intro e _
  simp only [ids,sumOn,List.foldr_cons,List.foldr_nil,Rat.add_zero]

theorem Table.joint (a : f.Table rot d h mix rows) :
    f.Joint ((f.phases rot h).combine mix)
      (fun w => f.bill d (f.assign (rows w)) (f.offsets rot w))
      (fun s e => f.test d rot rows (s,e,true))
      (fun s e => f.test d rot rows (s,e,false)) :=
  ⟨a.link_pair,a.invoice⟩

end Flow
end Offline2087.Offer
