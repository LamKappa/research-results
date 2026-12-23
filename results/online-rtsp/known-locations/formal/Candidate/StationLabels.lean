import Candidate.NoticeShares
import Candidate.WalkCost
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

structure IndexedStation (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (a : Listing.Station V) : Prop where
  fixed : project d se t o a.1=a.1
  label : a.2.1≠[] → ∃ b ∈ labelList se t, center d se t o b=a.1 ∧ a.2.1⊆cell d pool se t b

def localMark (r : V → Rat) (a : Listing.Station V) (T : Rat) (z : V) := z∈requirements a ∧ T<r z

omit [DecidableEq V] in
theorem active_customer {z : V} (m : z∈a0.2.1) : z∈requirements a0 :=
  List.mem_append_right _ m

theorem IndexedStation.all_at (h : IndexedStation d pool se t o a0)
    {z : V} (m : z∈requirements a0) : project d se t o z=a0.1 := by
  rcases List.mem_append.mp m with e|e
  · have v : z=a0.1 := by
      unfold centerList at e;split at e
      · exact List.mem_singleton.mp e
      · contradiction
    rw [v,h.fixed]
  · obtain ⟨b,_,q,v⟩ := h.label (List.ne_nil_of_mem e)
    rw [←q];exact project_eq (of_decide_eq_true (List.mem_filter.mp (v e)).2) _

theorem positive_quote (st : Refill.Standing pool vs a0.2.1 a0.1)
    (pos : 0<Refill.quote d pool a0.1 a0.2.1 r T) :
    ∃ z ∈ a0.2.1, T<r z := by
  apply Classical.byContradiction;intro no
  have k := st.survey r T
  have m : Refill.Rest a0.1 pool (Refill.inspect pool a0.1 a0.2.1 r T) [] := by
    refine ⟨st.full,st.distinct,k.center,k.unique,List.nodup_nil,by simp,?_⟩
    intro x a
    rcases (Refill.inspect_iff st.full).mp a with l|⟨u,e⟩
    · exact List.mem_singleton.mpr l
    · exact False.elim (no ⟨x,u,e⟩)
  have payment := Refill.limited_cost m d
  rw [via_nil,d.diag] at payment
  unfold Refill.quote at pos;grind

theorem IndexedStation.charge (a : IndexedStation d pool se t o a0)
    (h : Geometry d pool o se s t K) (st : Refill.Standing pool vs a0.2.1 a0.1)
    (tag : W=0 ∨ W=Refill.quote d pool a0.1 a0.2.1 r T)
    (last : endpoint x l=o) (all : ∀ z, localMark r a0 T z → z∈x::l)
    (fresh : a0.1∉front) :
    W+available d pool se s t o x l front≤available d pool se s t o x l (a0.1::front) := by
  by_cases u : 0<W
  · have e := tag.resolve_left (by grind)
    obtain ⟨z,f,_⟩ := positive_quote st (show 0<Refill.quote d pool a0.1 a0.2.1 r T by grind)
    obtain ⟨b,j,m,k⟩ := a.label (List.ne_nil_of_mem f)
    have q := st.survey r T
    have prices : Tracks d pool se t o x l b (Refill.inspect pool a0.1 a0.2.1 r T) := by
      rw [Tracks,m]
      refine ⟨q.unique,q.center,?_⟩
      intro v g
      rcases (Refill.inspect_iff st.full).mp g with y|⟨y,w⟩
      · exact .inl y
      · exact .inr ⟨k y,all v ⟨active_customer y,w⟩⟩
    have out := charge_one h st.full last j prices (front:=front) (by rwa [m])
    rw [m] at out;rw [e];exact out
  · have := avail_more d pool se s t o x l front a0.1;grind

end OnlineRTSP.Geo

