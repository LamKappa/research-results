import Candidate.OnlineDrive
import Candidate.OfferRecord
namespace OnlineRTSP.Drive
open Network
variable {V : Type} {d : Space V} {r r' : V → Rat} {o x y z : V}
    {t u v w h : Rat} {s a b c : Script V} {l m : List V}

variable {f : Stops V} {H : List V}


variable [DecidableEq V] {look : V → Rat}

def reads (log : Journal V) := Stored.lookup 0 log.2.2
def Fits (t : Journal V) (look : V → Rat) := ∀ z ∈ t.2.2, look z.1=z.2

theorem reads_fit (n : l.Nodup) (d : Space V) (o : V) (f : Stops V) (r : V → Rat)
    (x : V) (t : Rat) :
    let a := travel d o f r x t l
    Fits a (reads a) := by
  intro a z m
  have nd : (a.2.2.map Prod.fst).Nodup := by unfold a;rw [order];exact n
  exact Stored.lookup_key _ nd (show (z.1,z.2) ∈ a.2.2 from m)

omit [DecidableEq V] in
theorem HasStops.view (k : HasStops d f l) (o x : V) (start : 0 ≤ t)
    (eq : Fits (travel d o f r x t l) look) :
    ∀ y ∈ l, t+d.d x y ≤ look y ∧ look y ≤ (travel d o f r x t l).1 := by
  intro y m
  rw [←order d o f r x t l] at m
  obtain ⟨z,n,rfl⟩ := List.mem_map.mp m
  rw [eq _ n];exact k.min_date r o x start n

omit [DecidableEq V] in
theorem receipt (d : Space V) (o x : V) (eq : Fits (travel d o f r x t l) look) :
    let a := travel d o f r x t l
    a.1=t+via d x o l+sumOn l (fun y => (f r y (look y)).1) ∧
    done a.2.1=l.flatMap (fun y => done (f r y (look y)).2) := by
  induction l generalizing x t with
  | nil =>
    constructor
    · change t+d.d x o=t+via d x o []+0
      rw [via_nil,Rat.add_zero]
    · rfl
  | cons y l ih =>
    let u := t+d.d x y
    let rest := travel d o f r y (u+(f r y u).1) l
    have e : look y=u := eq _ (.head _)
    have fits : Fits rest look := fun z m => eq z (.tail _ m)
    have j : rest.1=u+(f r y u).1+via d y o l+sumOn l (fun y => (f r y (look y)).1) ∧
        done rest.2.1=l.flatMap (fun v => done (f r v (look v)).2) :=
      ih y fits
    constructor
    · rw [via_step]
      change rest.1=t+(d.d x y+via d y o l)+((f r y (look y)).1+
        sumOn l (fun y => (f r y (look y)).1))
      rw [j.1,e];unfold u;grind
    · change done ((f r y u).2++rest.2.1)=_
      rw [done_append,j.2,List.flatMap_cons,e]

end OnlineRTSP.Drive
