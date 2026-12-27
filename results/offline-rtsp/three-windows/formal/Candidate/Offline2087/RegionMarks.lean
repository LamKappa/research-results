import Candidate.Offline2087.Region
namespace Offline2087.Blocks.Region
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {b : Region C V} {g : Routes C V} {q : Post C V} {u : List Nat}
    {i j : C} {x y : V} {e : Edge V} {B K M N : Nat}

omit [DecidableEq V] in
theorem active_iff : b.live i=true ↔ ∃ x, x∈b.marks i := by
  unfold live
  cases b.marks i <;> simp

omit [DecidableEq V] in
theorem Setup.pivot (a : b.Setup) : b.center∈pins b.p b.pin.1 := has_pin.mpr a.valid

omit [DecidableEq V] in
theorem real_active (m : x∈pins b.p i) : b.live i=true :=
  active_iff.mpr ⟨_,List.mem_append_left _ m⟩

omit [DecidableEq V] in
theorem Setup.real (a : b.Setup) (h : b.live i=true) : ∃ x, x∈pins b.p i := by
  obtain ⟨x,u⟩ := active_iff.mp h
  rcases List.mem_append.mp u with m|m
  · exact ⟨x,m⟩
  by_cases k : b.pin.1=i
  · rw [←k];exact ⟨_,a.pivot⟩
  · rw [ite_eq_right k] at m;contradiction

omit [DecidableEq V] in
theorem Setup.dormant (a : b.Setup) : b.live i=false ↔ pins b.p i=[] := by
  constructor
  · intro v
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x m;have := real_active m;grind
  · intro z
    by_cases k : b.live i=true
    · obtain ⟨_,u⟩ := a.real k;rw [z] at u;contradiction
    · grind

omit [DecidableEq V] in
theorem Setup.projected (a : b.Setup) (m : x∈b.marks i) : b.project x∈pins b.p i := by
  by_cases k : b.area x=true
  · rw [project,ite_eq_left k]
    rcases List.mem_append.mp m with u|u
    · exact u
    split at u
    · have h := (List.mem_filter.mp u).2;grind
    · contradiction
  · rw [project,ite_eq_right k]
    rcases List.mem_append.mp m with u|u
    · exact False.elim (k (a.included _ (has_pin.mp u)))
    split at u
    · next h => rw [←h];exact a.pivot
    · contradiction

omit [DecidableEq V] in
theorem holds (b : Region C V) (i : C) : b.marks i⊆b.ports := by
  intro x m
  rcases List.mem_append.mp m with a|a
  · exact List.mem_append_left _ (real_port a)
  · split at a
    · exact List.mem_append_right _ a
    · contradiction

omit [DecidableEq V] in
theorem anchor_mem (k : b.live i=true) : b.anchor i∈b.marks i := by
  obtain ⟨x,m⟩ := active_iff.mp k
  rw [anchor];generalize b.marks i=l at m ⊢
  cases l with
  | nil => contradiction
  | cons x l => exact .head _

omit [DecidableEq V] in
theorem earliest {l : List C} (m : i∈l) :
    b.choose l∈l ∧ rank b.f (b.choose l)≤rank b.f i := by
  have h : l.headD b.pin.1 ∈ l := by
    cases l with
    | nil => contradiction
    | cons a l => exact .head _
  have k : b.choose l ∈ l.headD b.pin.1::l := cheapest_mem ..
  exact ⟨(List.mem_cons.mp k).elim (fun e => by rw [e];exact h) id,
    Rat.natCast_le_natCast.mp (cheapest_le (fun a => (rank b.f a:Rat))
      _ _ (.tail _ m))⟩

omit [DecidableEq V] in
theorem Setup.start (a : b.Setup) : b.live b.origin=true := by
  have k := real_active a.pivot
  have t : b.pin.1∈b.f.labels.filter b.live := List.mem_filter.mpr ⟨a.regular.colors _,k⟩
  exact (List.mem_filter.mp (earliest (b:=b) t).1).2

omit [DecidableEq V] in
theorem Setup.initial (a : b.Setup) (k : b.live i=true) :
    rank b.f b.origin≤rank b.f i :=
  (earliest (b:=b) (List.mem_filter.mpr ⟨a.regular.colors i,k⟩ : i∈b.f.labels.filter b.live)).2

omit [DecidableEq V] in
theorem Setup.first (a : b.Setup) (x : V) : b.live (b.first x)=true := by
  unfold Region.first;split
  · cases e : b.f.labels.filter (b.possible x) with
    | nil => exact real_active a.pivot
    | cons t l =>
      have q := (earliest (b:=b) (l:=t::l) (i:=t) (.head _)).1
      have k := (List.mem_filter.mp (show b.choose (t::l) ∈ b.f.labels.filter (b.possible x)
        from e.symm ▸ q)).2
      simp only [possible,Bool.and_eq_true] at k;exact k.1
  · exact real_active a.pivot

omit [DecidableEq V] in
theorem Setup.due (a : b.Setup) (v : b.area x=true) (j : C)
    (m : b.live j=true) (e : rank b.f (b.f.due x)≤rank b.f j) :
    rank b.f (b.f.due x)≤rank b.f (b.first x) ∧ rank b.f (b.first x)≤rank b.f j := by
  have y : j∈b.f.labels.filter (b.possible x) :=
    List.mem_filter.mpr ⟨a.regular.colors _,by simp [possible,m,e]⟩
  have k := earliest (b:=b) y
  have o := (List.mem_filter.mp k.1).2
  rw [Region.first,ite_eq_left v]
  simp only [possible,Bool.and_eq_true,decide_eq_true_eq] at o
  exact ⟨o.2,k.2⟩
end Offline2087.Blocks.Region
