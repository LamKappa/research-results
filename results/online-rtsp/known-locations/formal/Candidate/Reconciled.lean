import Candidate.TransferSpine
import Candidate.PrepareStops
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}

variable {pairs : V → List V} {done : List V} {charge : V → Rat} {J : Nat}
    {g0 : Enclose.Book}
variable {P Q Xsub targets1 taken todo rear : List V} {j z h : V}
    {A0 : Deterministic.Launch} {u0 : Deterministic.GroupData V}
    {ticket : V×Route.Plan V} {W : Route.Series V} {req : V→Bool} {rack : V→Route.Tariff}
    {alt : Alternates V}

omit [DecidableEq V] in
theorem distribute {l : List V} {paid later original : V→List V}
    (per : ∀ x∈l,(paid x++later x).Perm (original x)) :
    (l.flatMap paid++l.flatMap later).Perm (l.flatMap original) := by
  induction l with
  | nil => exact .refl _
  | cons x l ih =>
    have g := per x (.head _)
    have t := ih (fun y m => per y (.tail x m))
    have z : (l.flatMap paid++later x).Perm (later x++l.flatMap paid) := List.perm_append_comm
    have u := (z.append_right (l.flatMap later)).append_left (paid x)
    have v := g.append t
    simp only [List.flatMap_cons,List.append_assoc] at u v ⊢
    exact u.trans v

omit [DecidableEq V] in
theorem cleared_only {l : List V} {paid original : V→List V} (per : ∀ x∈l,(paid x).Perm (original x)) :
    (l.flatMap paid).Perm (l.flatMap original) := by
  induction l with
  | nil => exact .refl _
  | cons x l ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (per x (.head _)).append (ih (fun y m => per y (.tail x m)))

omit [DecidableEq V] in
theorem joined_duties {paid original later : V→List V} (all : (taken++line).Perm X)
    (done0 : ∀ x∈taken,(paid x).Perm (original x))
    (pending : ∀ x∈line,(paid x++later x).Perm (original x)) :
    (X.flatMap paid++line.flatMap later).Perm (X.flatMap original) := by
  have pre := (all.symm.flatMap_right paid).append_right (line.flatMap later)
  rw [List.flatMap_append,List.append_assoc] at pre
  have last := all.flatMap_right original
  rw [List.flatMap_append] at last
  exact pre.trans (((cleared_only done0).append (distribute pending)).trans last)

variable {paid rem : V→List V}

structure Assignment (d : Space V) (se : List (Ball V)) (t : Stage V)
    (X done served : List V) (pairs paid rem : V→List V) (taken line : List V) : Prop where
  all : (taken++line).Perm X
  gone : ∀ x∈taken, (paid x).Perm (jobsAt d se t done pairs x)
  left : ∀ x∈line, rem x⊆collectLeft d se t pairs x
  split : ∀ x∈line, (paid x++Listing.promises (decide (x∉served)) x (rem x)).Perm
    (jobsAt d se t done pairs x)

def serviceLine (done : List V) (rem : V→List V) (charge : V→Rat) (line : List V) :=
  line.map (fun x => ((x,rem x,charge x,decide (x∉done)):Listing.Station V))

variable {served : List V}

theorem Assignment.serves (a : Assignment d se t (activePoints d pool se t o done) done served pairs
    paid rem taken line)
    (h : Geometry d pool o se s t K) (left : Outstanding d pool se t o done pairs)
    (full : ∀ v,v∈pool) (good : done.Nodup) (charge : V→Rat) :
    (done++((activePoints d pool se t o done).flatMap paid++
      (serviceLine served rem charge line).flatMap Listing.requirements)).Perm pool := by
  have x := joined_duties (later:=fun v => Listing.promises (decide (v∉served)) v (rem v))
    a.all a.gone a.split
  have w := complete_jobs left h full good (h.todos done).1
    (active_subset d pool se t o done) (fun _ m => m)
  rw [serviceLine,List.flatMap_map]
  exact (x.append_left done).trans w

end OnlineRTSP.Geo

