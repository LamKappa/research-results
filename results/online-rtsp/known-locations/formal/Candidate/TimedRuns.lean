import Candidate.TimedOptimal
namespace OnlineRTSP.Drive
open Network
abbrev Tick (V : Type) := Rat × V × Bool
abbrev Script (V : Type) := List (Tick V)
variable {V : Type} {d : Space V} {r r' : V → Rat} {o x y z : V}
    {t u v w h : Rat} {s a b c : Script V} {l m : List V}


def go (t : Rat) (x : V) : Tick V := (t,x,false)
def doJob (t : Rat) (x : V) : Tick V := (t,x,true)

def Legit (d : Space V) (r : V → Rat) (y : V) (u : Rat) : V → Rat → Script V → Prop
  | x,t,[] => x=y ∧ t ≤ u
  | x,t,(b,z,c)::s =>
    t ≤ b ∧ (c=true → x=z ∧ r z ≤ b) ∧ Legit d r y u z (if c then b else b+d.d x z) s

def Runs (d : Space V) (r : V → Rat) (x : V) (t : Rat) (s : Script V) (y : V) (u : Rat) :=
  Legit d r y u x t s

def done (l : Script V) := (l.filter (fun q => q.2.2)).map (fun q => q.2.1)

theorem done_append (s a : Script V) : done (s++a)=done s++done a := by
  simp only [done,List.filter_append,List.map_append]

theorem Runs.starts (q : Runs d r x t s y u) (from0 : h ≤ t) : Runs d r x h s y u := by
  cases s with
  | nil => exact ⟨q.1,Rat.le_trans from0 q.2⟩
  | cons z s => exact ⟨Rat.le_trans from0 q.1,q.2⟩

theorem Runs.thenRun (q : Runs d r x t a y u) (g : Runs d r y u b z v) :
    Runs d r x t (a++b) z v := by
  induction a generalizing x t with
  | nil => obtain ⟨rfl,e⟩ := q;exact g.starts e
  | cons f a ih => exact ⟨q.1,q.2.1,ih q.2.2⟩

theorem Runs.finishes (p : Runs d r x t s y u) (late : u ≤ v) :
    Runs d r x t s y v := by
  simpa using p.thenRun (show Runs d r y u [] y v from ⟨rfl,late⟩)

theorem Runs.forward (q : Runs d r x t a y u) : t+d.d x y ≤ u := by
  induction a generalizing x t with
  | nil =>
    obtain ⟨rfl,e⟩ := q
    rw [d.diag,Rat.add_zero];exact e
  | cons f a ih =>
    obtain ⟨b,z,c⟩ := f
    obtain ⟨le,ok,s⟩ := q
    have p := ih s
    have := d.tri x z y
    cases c with
    | false => change b+d.d x z+d.d z y ≤ u at p;grind
    | true => have := (ok rfl).1;change b+d.d z y ≤ u at p;grind

theorem Runs.later (q : Runs d r x t a y u) : t ≤ u := by
  have := q.forward;have := d.pos x y;grind

theorem Runs.released (q : Runs d r x t a y u) (m : z ∈ done a) : r z ≤ u := by
  induction a generalizing x t with
  | nil => contradiction
  | cons f a ih =>
    obtain ⟨b,v,c⟩ := f
    obtain ⟨_,ok,s⟩ := q
    cases c with
    | false => exact ih s m
    | true =>
      change z ∈ v::done a at m
      rcases List.mem_cons.mp m with rfl|m
      · exact Rat.le_trans (ok rfl).2 (Runs.later s)
      · exact ih s m

theorem noOp (d : Space V) (r : V → Rat) (x : V) (t : Rat) : Runs d r x t [] x t :=
  ⟨rfl,Rat.le_refl⟩

theorem move (d : Space V) (r : V → Rat) (x y : V) (t : Rat) :
    Runs d r x t [go t y] y (t+d.d x y) :=
  ⟨Rat.le_refl,by simp,noOp ..⟩

theorem serve (d : Space V) (h : r x ≤ t) :
    Runs d r x t [doJob t x] x t :=
  ⟨Rat.le_refl,fun _ => ⟨rfl,h⟩,noOp ..⟩

def throughTime (h : Rat) (s : Script V) := s.takeWhile (fun z => decide (z.1 ≤ h))

def See (r r' : V → Rat) (h : Rat) :=
  ∀ x, ∀ v ≤ h, r x ≤ v ↔ r' x ≤ v

def Online (f : (V → Rat) → Script V) :=
  ∀ r r' h, See r r' h → throughTime h (f r)=throughTime h (f r')

theorem Runs.future (q : Runs d r x t a y u) (nt : h<t) :
    throughTime h a=[] := by
  cases a with
  | nil => rfl
  | cons f a =>
    have le := q.1
    simp [throughTime,List.takeWhile,show ¬ f.1 ≤ h by grind]

end OnlineRTSP.Drive
