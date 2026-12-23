import Candidate.CarryJobs
namespace OnlineRTSP.Drive
open Network
abbrev Move (V : Type) := Rat × Script V
abbrev Stops (V : Type) := (V → Rat) → V → Rat → Move V
abbrev Journal (V : Type) := Rat × Script V × List (V × Rat)
variable {V : Type} {d : Space V} {r r' : V → Rat} {o x y z : V}
    {t u v w h : Rat} {s a b c : Script V} {l m : List V}

variable {f : Stops V} {H : List V}


structure HasStops (d : Space V) (f : Stops V) (l : List V) : Prop where
  legal : ∀ r x, x ∈ l → ∀ t, 0 ≤ t → Runs d r x t (f r x t).2 x (t+(f r x t).1)
  fixed : ∀ r r' x, x ∈ l → ∀ t, 0 ≤ t → See r r' t → f r x t=f r' x t

def travel (d : Space V) (o : V) (f : Stops V) (r : V → Rat) :
    V → Rat → List V → Journal V
  | x,t,[] => (t+d.d x o,[go t o],[])
  | x,t,y::l =>
    let u := t+d.d x y
    let p := f r y u
    let rest := travel d o f r y (u+p.1) l
    (rest.1,go t y::(p.2++rest.2.1),(y,u)::rest.2.2)

theorem HasStops.less (k : HasStops d f l) (sub : m ⊆ l) : HasStops d f m :=
  ⟨fun r x h => k.legal r x (sub h),fun r r' x h => k.fixed r r' x (sub h)⟩

theorem HasStops.charge (k : HasStops d f l) (r : V → Rat) (m : x ∈ l) (y : V)
    (pos : 0 ≤ t) : 0 ≤ (f r x (t+d.d y x)).1 := by
  have z := d.pos y x
  have := (k.legal r x m (t+d.d y x) (by grind)).later
  grind

theorem HasStops.works (k : HasStops d f l) (r : V → Rat) (o x : V) (pos : 0 ≤ t) :
    let run := travel d o f r x t l
    Runs d r x t run.2.1 o run.1 := by
  induction l generalizing x t with
  | nil => exact move d r x o t
  | cons y l ih =>
    have start : 0 ≤ t+d.d x y := by have := d.pos x y;grind
    have p := k.legal r y (.head _) _ start
    have q := ih (k.less (fun _ m => .tail _ m)) y (t:=t+d.d x y+(f r y (t+d.d x y)).1)
      (Rat.le_trans start p.later)
    exact (move d r x y t).thenRun (p.thenRun q)

theorem order (d : Space V) (o : V) (f : Stops V) (r : V → Rat) (x : V) (t : Rat) (l : List V) :
    (travel d o f r x t l).2.2.map Prod.fst=l := by
  induction l generalizing x t with
  | nil => rfl
  | cons y l ih => exact congrArg (List.cons y) (ih ..)

theorem HasStops.min_date (k : HasStops d f l) (r : V → Rat) (o x : V) (pos : 0 ≤ t)
    {a : V × Rat} (m : a ∈ (travel d o f r x t l).2.2) :
    t+d.d x a.1 ≤ a.2 ∧ a.2 ≤ (travel d o f r x t l).1 := by
  induction l generalizing x t with
  | nil => contradiction
  | cons y l ih =>
    let u := t+d.d x y
    let v := u+(f r y u).1
    have u0 : 0 ≤ u := by unfold u;have := d.pos x y;grind
    have vv : u ≤ v := (k.legal r y (.head _) u u0).later
    have live : 0 ≤ v := Rat.le_trans u0 vv
    have f0 : HasStops d f l := k.less (fun _ m => .tail _ m)
    change a ∈ (y,u)::(travel d o f r y v l).2.2 at m
    change _ ∧ _ ≤ (travel d o f r y v l).1
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨Rat.le_refl,Rat.le_trans vv (f0.works r o y live).later⟩
    · have ⟨w,q⟩ := ih f0 y live m
      refine ⟨?_,q⟩
      have := d.tri x y a.1
      unfold u at vv;grind

end OnlineRTSP.Drive
