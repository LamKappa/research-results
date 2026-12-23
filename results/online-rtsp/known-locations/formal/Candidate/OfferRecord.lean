import Candidate.GroupFaces
namespace OnlineRTSP.Stored

variable {A B : Type} [DecidableEq A] {t : Table A B} {x : A} {y : B}

theorem lookup_missing (base : B) (miss : x ∉ t.map Prod.fst) : lookup base t x=base := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    rw [lookup,ite_eq_right miss.1];exact ih miss.2

theorem lookup_key (base : B) (nd : (t.map Prod.fst).Nodup) (hit : (x,y) ∈ t) :
    lookup base t x=y := by
  induction t with
  | nil => contradiction
  | cons r t ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hit with rfl|v
    · rw [lookup,ite_eq_left rfl]
    · have a : x ∈ t.map Prod.fst := List.mem_map.mpr ⟨_,v,rfl⟩
      rw [lookup,ite_eq_right (show x≠r.1 by grind)]
      exact ih nd v

end OnlineRTSP.Stored

namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {j : V} {w : Route.Series V} {rack : V → Route.Tariff}

variable {l : Route.Bundle V} {req : V → Bool} {k : Route.Plan V}


def offerAt (l : Route.Bundle V) (x : V) : Route.Record V := (x,Stored.lookup Route.zeroTicket l x)

theorem entry_exact (nd : X.Nodup) (keys : (l.map Prod.fst).Perm X)
    {k : Route.Record V} (hit : k ∈ l) : offerAt l k.1=k := by
  rw [offerAt,Stored.lookup_key _ (keys.symm.nodup nd) (show (k.1,k.2) ∈ l from hit)]

theorem entry_belongs (nd : X.Nodup) (keys : (l.map Prod.fst).Perm X)
    (inc : x ∈ X) : offerAt l x ∈ l := by
  obtain ⟨v,q,e⟩ := List.mem_map.mp (keys.symm.subset inc)
  rw [←e,entry_exact nd keys q];exact q

theorem entry_bill (nd : X.Nodup) (keys : (l.map Prod.fst).Perm X) (f : Route.Record V → Rat) :
    sumOn X (fun x => f (offerAt l x)) = sumOn l f := by
  rw [←sum_perm keys,sum_map]
  exact sumOn_congr _ (fun _ m => congrArg f (entry_exact nd keys m))

def quote1 (l : Route.Bundle V) (x : V) := Route.value1 (offerAt l x)
def quote2 (l : Route.Bundle V) (x : V) := Route.value2 (offerAt l x)

theorem missing_quota (keys : (l.map Prod.fst).Perm X) (off : x ∉ X) :
    quote1 l x=0 ∧ quote2 l x=0 := by
  unfold quote1 quote2 offerAt
  rw [Stored.lookup_missing Route.zeroTicket (show x ∉ l.map Prod.fst from fun m => off (keys.subset m))]
  exact ⟨rfl,rfl⟩

theorem entry_bounds (nd : X.Nodup) (keys : (l.map Prod.fst).Perm X)
    (trusted : ∀ x ∈ X, (rack x).Trusted) (valid : Route.realized rack w l) (x : V) :
    0 ≤ quote1 l x ∧ 0 ≤ quote2 l x ∧ quote1 l x ≤ 2*balance X rack x/3 := by
  rw [balance];split
  · rename_i inc
    have e : Route.Tariff.Bid (rack x) (quote1 l x) (quote2 l x) :=
      (valid _ (entry_belongs nd keys inc)).1
    exact ⟨Rat.le_trans (trusted x inc).upper.1 e.floor,e.extra,e.top⟩
  · rename_i miss
    have := missing_quota keys miss;grind
end OnlineRTSP.Geo
