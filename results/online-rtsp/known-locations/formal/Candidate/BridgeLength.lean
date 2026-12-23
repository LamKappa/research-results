import Candidate.EntryClock
import Candidate.ErasedLoss
namespace OnlineRTSP.Advance
open Network Deterministic Listing
variable {V : Type} [DecidableEq V] {d : Space V} {pool vs left done : List V}
    {o x y : V} {u v : List V × List V} {r r' : V → Rat}
    {F R L P D B S N Z W H K G Y X q c p a w time now : Rat}
    {inside : Bool} {plan : Option (List V × List V)}
variable {se : List (Geo.Ball V)} {s t : Geo.Stage V}
    {line taken X : List V} {parts rem pairs paid : V→List V}
    {lots : V→Lot} {over : V→Rat} {entry : Test} {z : Record16} {head : Bool} {C : Rat}
variable {served selected pre own P Q post pure delayed : List V} {tag : V→Bool}
    {trial : V→List V × List V} {mark : V→Rat} {stamp : V→Rat} {i j : V} {J : Nat}
variable {need : V→List V}
variable {route : Type} {init : Launch} {offer : Proposal route} {delay : Rat}
    {W0 : Route.Series V} {pivot : V} {tasks : V→Task V} {routeIn : List V}

structure Bridge (d : Space V) (o : V) (p : Proposal route) (entry : Entry)
    (X pre taken line : List V) (j : V) (L : Rat) : Prop where
  order : (taken++line).Perm X
  clean : pre.Nodup
  subset : pre⊆X
  skipped : taken⊆pre
  actual : via d o j pre≤L
  total : L+via d j o line≤p.first+p.second
  leg : d.d o j≤HeadRule.rearAmount p L entry
  distance : entry=.back → L=p.first

omit [DecidableEq V] in
theorem held_amount (d : Space V) (x y : V) (l : List V) : d.d x y≤via d x y l := by
  have k := Network.direct d x (l++[y])
  rw [Route.via_endpoint] at k;exact k

theorem bridge_back (a : Geo.NamedPair d X o pivot W0 P Q) (nd : X.Nodup)
    (one : offer.first=Route.toll d true W0) (two : offer.second=Route.toll d false W0) :
    Bridge d o offer .back X P (Geo.exclusive P Q) Q pivot offer.first := by
  have x := a.cost1;have y := a.cost2
  refine ⟨Geo.transfer_back a nd,a.clear1,a.fit1,fun _ m => (List.mem_filter.mp m).1,?_,?_,?_,fun _ => rfl⟩
  · exact one.symm ▸ x
  · rw [two];exact Rat.add_le_add_left.mpr y
  · change d.d o pivot≤offer.first
    rw [one];exact Rat.le_trans (held_amount d o pivot P) x

theorem bridge_front (a : Geo.NamedPair d X o pivot W0 P Q) (nd : X.Nodup)
    (one : offer.first=Route.toll d true W0) (two : offer.second=Route.toll d false W0)
    (eq : P=pre++j::post) (extra : Rat) :
    Bridge d o offer (.front extra) X (pre++[j]) (Geo.exclusive pre Q) (Geo.frontLine j post Q)
      j (via d o j pre) := by
  have sub : (pre++[j]).Sublist P := by
    rw [eq]
    exact (List.Sublist.cons_cons j (List.nil_sublist _)).append_left pre
  refine ⟨Geo.transfer_all a nd eq,sub.nodup a.clear1,
    fun _ k => a.fit1 (sub.subset k),?_,?_,?_,held_amount ..,by simp⟩
  · exact fun _ k => List.mem_append_left _ (List.mem_filter.mp k).1
  · rw [Geo.through_vertex,via_nil,d.diag,Rat.add_zero];exact Rat.le_refl
  · rw [one,two];exact Geo.transfer_budget a eq

theorem balance_eq (init : Launch) (offer : Proposal route) (delay : Rat) :
    Geo.trigger init+offer.first+offer.second+
      (HeadRule.status init offer delay).F=1+init.x+delay := by
  rw [HeadRule.status,record_exact]
  simp only [Geo.trigger,free,buffer,Deterministic.extra];grind

end OnlineRTSP.Advance

