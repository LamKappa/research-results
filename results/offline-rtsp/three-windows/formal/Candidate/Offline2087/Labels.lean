import Candidate.Offline2087.Perform
import Candidate.Offline2087.CostsCells
namespace Offline2087.Offer
open OnlineRTSP OnlineRTSP.Network Payment Price
open Circle (atPhase)

abbrev ArcId (V : Type) := Slot × Edge V × Bool
def orient {V : Type} (i : ArcId V) : Edge V := if i.2.2 then (i.2.1.2,i.2.1.1) else i.2.1
def ids {V : Type} (s : Slot) (e : Edge V) : List (ArcId V) := [(s,e,true),(s,e,false)]

structure BranchRow (V : Type) where
  arcs : List (ArcId V)
  start : ArcId V → Nat
  lower : ArcId V → Vector3

namespace Flow
variable {V : Type} [DecidableEq V] (f : Flow V)

def names := f.labels.flatMap (fun s => f.links.flatMap (ids s))
def cutsAt (j : Nat) := f.vs.map (fun v => values (f.Y v) j)
def laws (j : Nat) := Circle.integrate (f.cutsAt j)
def assign (w : BranchRow V) : Board V (ArcId V) :=
  ⟨w.arcs,orient,(fun t => t.1.tag),w.start,w.lower,f.Y,f.port,f.laws⟩
def emptyRow : BranchRow V := ⟨[],(fun t => t.1.tag),(fun _ _ => 0)⟩
def ref (d : Space V) (v : ArcId V) := (f.assign emptyRow).sourceArc f.vs d f.r v

omit [DecidableEq V] in
theorem law_Y (full : ∀ v, v ∈ f.vs) (v : V) (j : Nat) :
    (f.laws j).mean (toss (values (f.Y v) j))=values (f.Y v) j :=
  Circle.exact_toss (List.mem_map.mpr ⟨v,full _,rfl⟩) (value_unit _ _).1 (value_unit _ _).2

variable {f}

theorem clear (h : f.Data) (full : ∀ v, v ∈ f.vs) : (f.assign emptyRow).Sound := by
  refine ⟨fun v => h.order v (full _),?_,?_,?_,?_,?_⟩
  · intro _ m;contradiction
  · intro _ m;contradiction
  · intro j _ m
    exact ⟨fun v => value_unit ..,fun _ => Nat.zero_le _,fun _ h => False.elim (by contradiction),
      fun _ h => False.elim (by contradiction)⟩
  · exact fun j _ _ => ⟨fun v => f.law_Y full _ _,fun _ h => False.elim (by contradiction)⟩
  · intro _ m;contradiction

theorem reference (h : f.Data) (full : ∀ v, v ∈ f.vs) (d : Space V)
    (v : ArcId V) (k : v.1 ∈ f.labels) : (f.ref d v).Valid := by
  let b := f.assign emptyRow
  have valid := clear h full
  have home : b.root f.r=true := decide_eq_true h.home
  refine ⟨d.pos ..,⟨valid.order _,valid.order _⟩,h.bands _ k,Nat.le_refl _,?_,?_,?_,?_⟩
  · intro j _ _
    exact ⟨Rat.le_refl,(value_unit _ _).1,fun _ => rfl⟩
  · intro j m s;exact ColumnData.range_diff (valid.late j m (fun _ => false)) full d home v s
  · intro j _ _
    have z : toss 0=fun _ => 0 := by
      funext s;unfold toss;exact ite_eq_right (by have := clamp_range s;grind)
    change (f.laws j).mean (toss 0)=0
    rw [z,Law.const]
  · intro j m _
    have q := (b.data j (fun _ => false)).cap_delta f.vs d f.r v
      (valid.moment j m (fun _ => false))
    have e : (b.data j (fun _ => false)).kappa v=(f.ref d v).height j := by
      change max (values (f.Y (orient v).1) j) (values (f.Y (orient v).2) j) =
        max (values (f.Y (orient v).2) j) (values (f.Y (orient v).1) j)
      grind
    rw [e] at q;exact q

theorem two_directions (h : f.Data) (full : ∀ v, v ∈ f.vs) (d : Space V)
    (s : Slot) (k : s ∈ f.labels) (e : Edge V) :
    (f.ref d (s,e,true)).Opposite (f.ref d (s,e,false)) := by
  refine ⟨reference h full d _ k,reference h full d _ k,d.symm ..,rfl,rfl,rfl,rfl,?_⟩
  intro j _ t
  let u := distTo d (nearest f.vs d f.r (((f.assign emptyRow).data j (fun _ => false)).small t))
  change u e.1-u e.2= -(u e.2-u e.1)
  grind

theorem same_template (f : Flow V) (d : Space V) (w : BranchRow V) (v : ArcId V) :
    Arc.Same ((f.assign w).sourceArc f.vs d f.r v) (f.ref d v) :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

omit [DecidableEq V] in
theorem mem_names {v : ArcId V} : v ∈ f.names ↔ v.1 ∈ f.labels ∧ v.2.1 ∈ f.links := by
  rcases v with ⟨s,e,k⟩
  simp only [names,List.mem_flatMap,ids,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · rintro ⟨_,m,_,n,a⟩;grind
  · rintro ⟨m,n⟩;exact ⟨_,m,_,n,by cases k <;> simp⟩

omit [DecidableEq V] in
theorem names_clean (f : Flow V) (h : f.labels.Nodup) (k : f.links.Nodup) : f.names.Nodup := by
  apply nodup_flat h
  · intro s
    apply nodup_flat k
    · intro e;simp [ids]
    · intro x y u a b;simp only [ids,List.mem_cons,List.not_mem_nil] at a b;grind
  · intro x y u a b
    simp only [List.mem_flatMap,ids,List.mem_cons,List.not_mem_nil] at a b
    grind

end Flow
end Offline2087.Offer
