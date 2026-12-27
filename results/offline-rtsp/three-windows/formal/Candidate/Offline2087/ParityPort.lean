import Candidate.Offline2087.RegionBill
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent


variable {C V : Type}
def packet (labels : List C) (p : C → List V) := labels.flatMap (fun i => (p i).map (Prod.mk i))

theorem packet_iff {l : List C} {p : C → List V} {v : C × V} :
    v∈packet l p ↔ v.1∈l ∧ v.2∈p v.1 := by
  rcases v with ⟨i,x⟩
  simp only [packet,List.mem_flatMap,List.mem_map,Prod.mk.injEq];grind

theorem packet_clean {l : List C} (nd : l.Nodup) {p : C → List V}
    (k : ∀ i, (p i).Nodup) : (packet l p).Nodup := by
  apply nodup_flat nd
  · exact fun i => nodup_map_injective (k i) _ (fun _ _ e => (Prod.mk.inj e).2)
  · intro i j e x y
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp x
    obtain ⟨t,_,eq⟩ := List.mem_map.mp y
    exact (Prod.mk.inj eq).1.symm

theorem restore_packet [DecidableEq C] {l : List C} (nd : l.Nodup)
    (p : C → List V) (i : C) : pins (packet l p) i=if i∈l then p i else [] := by
  have left (x : C) (u : List V) :
      pins (u.map (Prod.mk x)) i=if x=i then u else [] := by
    induction u with
    | nil => simp [pins,select]
    | cons a u ih =>
      rw [List.map_cons,show (x,a)::u.map (Prod.mk x)=[(x,a)]++u.map (Prod.mk x) by rfl]
      change select _ _=_
      rw [select_join]
      change pins [(x,a)] i ++ pins _ i=_
      have t : pins [(x,a)] i=if x=i then [a] else [] := by
        by_cases k : x=i <;> simp [pins,select,k]
      rw [t,ih];split <;> rfl
  induction l with
  | nil => simp [packet,pins,select]
  | cons a l ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp nd
    change select (((p a).map (Prod.mk a))++packet l p) i=_
    rw [select_join]
    change pins ((p a).map (Prod.mk a)) i++pins (packet l p) i=_
    rw [left,ih t]
    by_cases k : i=a
    · subst i;simp [n]
    · simp [k,Ne.symm k]

variable [DecidableEq V] [DecidableEq C]

def parityList (f : Field C V) (g : Routes C V) (i : C) :=
  f.vs.filter (fun x => odd x (paint g i))
def target (f : Field C V) (g : Routes C V) :=
  packet f.labels (parityList f g)

variable {f : Field C V} {S : Side V} {p : Post C V} {g : Routes C V}

theorem Legal.costume (v : Legal f S p g) (a : Regular f) :
    (target f g).length≤p.length := by
  apply Comparison.totals (packet_clean a.clean (fun _ => a.nd.filter _))
  rintro ⟨i,x⟩ m
  exact has_pin.mp (v.odd i x (List.mem_filter.mp (packet_iff.mp m).2).2)

theorem target_eq (v : Regular f) (g : Routes C V) (i : C) :
    pins (target f g) i=parityList f g i := by
  rw [target,restore_packet v.clean,ite_eq_left (v.colors _)]

theorem target_flip (v : Regular f) (g : Routes C V) (i : C) (c : Side V) :
    Join.toggle (pins (target f g) i) c = flips c (paint g i) := by
  let z : Join.Instance V (Edge V) := ⟨id,incidence (paint g i)⟩
  have k (x : V) : Join.oddVertex z x=odd x (paint g i) :=
    (parity_of_incidence _ _).trans (odd_at ..)
  have t : pins (target f g) i=Cut.selected f.vs z := by
    rw [target_eq v,parityList,Cut.selected]
    rw [funext k]
  rw [t,Cut.xor_labels v.pts v.nd]
  exact parity_of_incidence ..

theorem target_even (v : Regular f) (g : Routes C V) (i : C) :
    Cut.EvenSet (pins (target f g) i) := by
  rw [Cut.EvenSet,target_flip v]
  exact Join.toggle_all_false (fun _ _ => rfl)

end Offline2087.Blocks
