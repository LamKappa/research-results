import Candidate.Offline2087.Frontier
import Candidate.Offline2087.Retain

namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

section
variable {C V : Type} [DecidableEq V] (f : Field C V) (S : Side V)
def survey (K : Nat) : List (Side V) :=
  let X := land f S
  let specs := choices X (K+1)
  X.flatMap fun r => specs.flatMap fun W => specs.flatMap fun L =>
    let a : Ground V := ⟨f.d,X,W,r⟩
    a.support.map (a.area L)
def candidates (K : Nat) := S::survey f S K
end

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {f : Field C V} {g h b : Routes C V} {S T : Side V} {p q : Post C V}
    {i j : C} {x y : V} {e : C × Edge V} {u : Edge V} {r : C × V}
    {K Q : Nat} {A B : Rat}

variable {a : Ground V} {z : Rent.Payment V}
structure Survey (f : Field C V) (S : Side V) (K : Nat) (a : Ground V) : Prop where
  cost : a.d=f.d
  points : a.xs=land f S
  good : a.Sound
  count : a.W.length≤K+1

theorem subset_length {A : Type} {l m : List A} (nd : l.Nodup) (s : l ⊆ m) :
    l.length≤m.length := Comparison.totals nd s

omit [DecidableEq C] in
theorem Survey.legal (q : Survey f S K a) (t : a.Legal z) : z.side∈survey f S K := by
  obtain ⟨u,s,n,x,m,e⟩ := t.generated
  have p : u∈choices (land f S) (K+1) :=
    choices_iff.mpr ⟨by rw [←q.points];exact fun _ b => q.good.included (s b),
      Nat.le_trans (subset_length n s) q.count⟩
  have w : a.W∈choices (land f S) (K+1) :=
    choices_iff.mpr ⟨by rw [←q.points];exact q.good.included,q.count⟩
  have r : a.root∈land f S := by rw [←q.points];exact q.good.included q.good.root
  refine List.mem_flatMap.mpr ⟨_,r,List.mem_flatMap.mpr ⟨_,w,
    List.mem_flatMap.mpr ⟨_,p,List.mem_map.mpr ⟨x,?_,?_⟩⟩⟩⟩
  · rw [←q.points,←q.cost];exact m
  · rw [←q.points,←q.cost];exact e.symm

omit [DecidableEq C] in
theorem Survey.split (q : Survey f S K a) (t : a.Legal z) (d : Regular f) :
    WithinSet z.side S ∧ (∃ x, z.side x=true) ∧ ∃ y, S y=true ∧ z.side y=false := by
  have eq : ∀ x∈a.xs, S x=true := fun _ m => (in_land d).mp (q.points ▸ m)
  obtain ⟨x,_,k⟩ := t.touches
  exact ⟨fun _ h => eq _ (t.included _ h),⟨x,k⟩,a.root,eq _ (q.good.included q.good.root),t.excludes⟩

omit [DecidableEq V] [DecidableEq C] in
theorem smaller (a : Regular f) (p : Proper S T) : (land f S).length < (land f T).length := by
  obtain ⟨u,h⟩ := p
  have x : ∃ x, T x=true ∧ S x=false := by
    apply Classical.byContradiction
    intro k
    exact h (fun y v => by have := fun t => k ⟨y,v,t⟩;grind)
  obtain ⟨x,m,k⟩ := x
  have nn : x ∉ land f S := fun j => by have := (in_land a).mp j;grind
  have p := List.nodup_cons.mpr ⟨nn,a.nd.filter S⟩
  exact subset_length p (m:=land f T) (List.cons_subset.mpr ⟨(in_land a).mpr m,
    fun v b => (in_land a).mpr (u v ((in_land a).mp b))⟩)
end Offline2087.Blocks
