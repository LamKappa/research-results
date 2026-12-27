import Candidate.Offline2087.Boundaries
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type} {T : Side V} {l : List (Side V)} {L : List (Rent.Payment V)}

def Proper (U T : Side V) := WithinSet U T ∧ ¬WithinSet T U
def Selected (L : List (Rent.Payment V)) (T : Side V) := ∃ s∈L, s.side=T
structure Front (L : List (Rent.Payment V)) (T : Side V) (l : List (Side V)) : Prop where
  disjoint : l.Pairwise separate
  each : ∀ x∈l, Selected L x ∧ Proper x T
  absorbs : ∀ s∈L, Proper s.side T → ∃ x∈l, WithinSet s.side x

theorem maximal (N : Laminar L) (T : Side V) :
    ∃ l, Front L T l := by
  classical
  let p := fun s : Rent.Payment V => decide (Proper s.side T)
  let A := (L.filter p).map Rent.Payment.side
  have mem (x) : x∈A ↔ Selected L x ∧ Proper x T := by
    simp only [A,List.mem_map,List.mem_filter,p,decide_eq_true_eq,Selected]
    constructor
    · rintro ⟨s,⟨m,h⟩,rfl⟩;exact ⟨⟨_,m,rfl⟩,h⟩
    · rintro ⟨⟨s,m,rfl⟩,v⟩;exact ⟨s,⟨m,v⟩,rfl⟩
  obtain ⟨l,h,k,u⟩ := antichain (l:=A) (by
    intro x i y j
    obtain ⟨⟨s,m,rfl⟩,_⟩ := (mem x).mp i
    obtain ⟨⟨t,w,rfl⟩,_⟩ := (mem y).mp j
    exact N _ m _ w)
  exact ⟨l,k,fun x i => (mem x).mp (h i),fun s i j => u s.side ((mem _).mpr ⟨⟨_,i,rfl⟩,j⟩)⟩

theorem Front.district (k : Front L T l) : District T (rest T l::l) :=
  subdivision k.disjoint (fun _ m => (k.each _ m).2.1)

theorem Front.internal (k : Front L T l) (nest : ∀ s∈L, Nested s.side T) {e : Edge V}
    (x : rest T l e.1=true) (y : rest T l e.2=true) :
    separatedBy L e=false := by
  obtain ⟨x₀,x'⟩ := rest_iff.mp x
  obtain ⟨y₀,y'⟩ := rest_iff.mp y
  apply List.any_eq_false.mpr
  intro s m
  have off (p : Proper s.side T) : s.side e.1=false ∧ s.side e.2=false := by
    obtain ⟨q,z,j⟩ := k.absorbs s m p
    have := x' _ z;have := y' _ z;have := j e.1;have := j e.2;grind
  by_cases b : WithinSet T s.side
  · simp [Rent.crosses,b _ x₀,b _ y₀]
  · by_cases t : Touch s.side T
    · have q := off ⟨(nest _ m t).resolve_right b,b⟩
      simp [Rent.crosses,q.1,q.2]
    · have q := fun x => t ⟨e.1,x,x₀⟩
      have r := fun y => t ⟨e.2,y,y₀⟩
      unfold Rent.crosses;grind

theorem Front.blank (k : Front L T l) (nest : ∀ s∈L, Nested s.side T)
    (d : Space V) (g : Routes C V) :
    value d (inner (rest T l) g) L=0 := by
  apply Eq.trans _ (all_zero (inner (rest T l) g))
  apply sumOn_congr;intro e m
  have v := (inner_iff.mp m).2
  rw [k.internal nest (e:=e.2) v.1 v.2];rfl

theorem Front.limit [DecidableEq V] (k : Front L T l) {W : List V}
    (h : ∀ s ∈ L, ∃ x∈W, s.side x=true) : l.length≤W.length := by
  apply cardinal k.disjoint
  intro U m
  obtain ⟨s,n,rfl⟩ := (k.each U m).1
  exact h s n

end Offline2087.Blocks
