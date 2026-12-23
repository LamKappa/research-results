import Candidate.StampRing
namespace OnlineRTSP.Circle
open Network
variable {V : Type} {d : Space V} {o v u : V} {l vs : List V} {R h x y p q t s : Rat}
    {a b : List (V × Rat)} {z : V × Rat}


def window (a : List (V × Rat)) (x h : Rat) :=
  (a.filter (fun z => decide (inside z.2 x h))).map Prod.fst

theorem window_iff : v ∈ window a x h ↔ ∃ p, (v,p) ∈ a ∧ inside p x h := by
  simp only [window,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b⟩,⟨m,i⟩,rfl⟩;exact ⟨b,m,i⟩
  · rintro ⟨p,m,i⟩;exact ⟨(v,p),⟨m,i⟩,rfl⟩

theorem dated_inside (d : Space V) (o : V) (endTime : Rat) (home : o ∈ vs)
    (seq : (z::a).Pairwise (forward d)) (loc : ∀ p ∈ z::a, p.1 ∈ vs)
    (limit : ∀ p ∈ z::a, p.2 ≤ endTime) :
    via d z.1 o (a.map Prod.fst) ≤ endTime-z.2+Geo.diameter d vs := by
  induction a generalizing z with
  | nil =>
    rw [List.map_nil,via_nil]
    have := Geo.diameter_bound d (loc z (.head _)) home
    have := limit z (.head _);grind
  | cons p a ih =>
    obtain ⟨u,v⟩ := List.pairwise_cons.mp seq
    have c := ih v (fun _ m => loc _ (.tail _ m)) (fun _ m => limit _ (.tail _ m))
    have q := u p (.head _)
    rw [List.map_cons,via_step];unfold forward at q;grind

theorem window_length (seq : a.Pairwise (forward d)) (home : o ∈ vs)
    (loc : ∀ p ∈ a, p.1 ∈ vs) (x : Rat) (nn : 0 ≤ h) :
    via d o o (window a x h) ≤ h+2*Geo.diameter d vs := by
  unfold window
  let chosen := a.filter (fun z => decide (inside z.2 x h))
  have sub : chosen.Sublist a := List.filter_sublist
  have bounds (p) (k : p ∈ chosen) : x ≤ p.2 ∧ p.2 < x+h := of_decide_eq_true (List.mem_filter.mp k).2
  change via d o o (chosen.map Prod.fst) ≤ _
  cases b : chosen with
  | nil => rw [List.map_nil,via_nil,d.diag];have := Geo.diameter_nonneg d vs;grind
  | cons v u =>
    rw [b] at sub bounds
    have q := dated_inside d o (x+h) home (seq.sublist sub) (fun _ m => loc _ (sub.subset m))
      (fun _ m => Rat.le_of_lt (bounds _ m).2)
    have a := (bounds v (.head _)).1
    have y := Geo.diameter_bound d home (loc v (sub.subset (.head _)))
    rw [List.map_cons,via_step];grind

def turn (d : Space V) (o : V) (l : List V) := first d o l++second d o l

theorem window_sub (d : Space V) (o : V) (l : List V) (x h : Rat) :
    window (turn d o l) x h ⊆ l := by
  intro v m
  obtain ⟨p,z,_⟩ := window_iff.mp m
  have f : v ∈ (turn d o l).map Prod.fst := List.mem_map.mpr ⟨(v,p),z,rfl⟩
  rw [turn,List.map_append,first,second,stamps_map,stamps_map] at f
  exact (List.mem_append.mp f).elim id id

theorem bound (home : o ∈ vs) (sub : l ⊆ vs) (x : Rat) (nn : 0 ≤ h) :
    via d o o (window (turn d o l) x h) ≤ h+2*Geo.diameter d vs := by
  apply window_length (travels ..) home _ x nn
  intro p m
  have u : p.1 ∈ (turn d o l).map Prod.fst := List.mem_map.mpr ⟨p,m,rfl⟩
  rw [turn,List.map_append,first,second,stamps_map,stamps_map] at u
  exact sub ((List.mem_append.mp u).elim id id)

end OnlineRTSP.Circle
