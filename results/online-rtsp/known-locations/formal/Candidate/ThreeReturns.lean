import Candidate.ReturnChoices
import Candidate.SelectedReturn
namespace OnlineRTSP.Geo
open Network Listing
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}

variable {a0 : Listing.Station V} {out : Listing.Output V} {parts : V → List V}
    {stops : List (Listing.Station V)} {tr : Listing.Trip V} {flat : Bool}
    {vs : List V} {R H W T U : Rat} {P : V → Prop} {rem : List V}

variable {J : Nat} {a1 : Alternates V} {bags : List (Parcel V)}

structure FullOptions {V : Type} (o : V) (X : List V) (a : Alternates V) : Prop where
  first : endpoint o a.2.2.1=a.2.1
  second : endpoint a.2.1 a.2.2.2=o
  old : X⊆o::a.1
  rear : X⊆a.2.1::a.2.2.2

def lengthCap (d : Space V) (o : V) (w : Alternates V) :=
  min (via d o o w.1) (min (length d o w.2.2.1+length d w.2.1 w.2.2.2)
    (2*length d w.2.1 w.2.2.2))

omit [DecidableEq V] in
theorem FullOptions.together (f : FullOptions o X a1) : X⊆o::roadPair a1 := by
  intro x m
  rcases List.mem_cons.mp (f.rear m) with rfl|w
  · rw [←f.first]
    exact List.mem_append_left a1.2.2.2 (last_used o a1.2.2.1)
  · exact .tail _ (List.mem_append_right _ w)

omit [DecidableEq V] in
theorem FullOptions.both (f : FullOptions o X a1) : X⊆o::reversedPair a1 :=
  fun _ h => .tail _ (List.mem_append_right _ (f.rear h))

theorem option_upper (h : Geometry d pool o se s t (2*sparseFactor J))
    (home : o∈X) (nd : X.Nodup) (sub : X⊆backbone d pool se t o)
    (more : FullOptions o X a1) :
    via d o o (bestExit d o X a1 J)≤lengthCap d o a1 := by
  have ⟨_,a,b,c⟩ := best_choice h home nd sub a1
  have x := a more.old;have y := b more.together;have z := c more.both
  obtain ⟨j,k⟩ := both_lengths d o a1 more.first more.second
  rw [j] at y;rw [k] at z;unfold lengthCap;grind

theorem LocatedList.last_set (data : LocatedList d pool se t o parts stops)
    (h : Geometry d pool o se s t (2*sparseFactor J)) (full : ∀ x,x∈pool)
    (tr : Listing.Trip V) :
    let X := wanted pool o (luggage stops tr.2.2)
    o∈X ∧ X.Nodup ∧ X⊆backbone d pool se t o := by
  refine ⟨wanted_iff.mpr ⟨full _,.inl rfl⟩,h.nd.filter _,?_⟩
  intro x i
  apply back_iff.mpr
  refine ⟨full x,?_⟩
  rcases (wanted_iff.mp i).2 with rfl|m
  · exact atRoot ..
  obtain ⟨⟨y,w⟩,z,rfl⟩ := List.mem_map.mp m
  have sub := (baggage z).1
  obtain ⟨a,g,j⟩ := List.mem_map.mp sub
  exact j ▸ (data.labelled a g).fixed

end OnlineRTSP.Geo

