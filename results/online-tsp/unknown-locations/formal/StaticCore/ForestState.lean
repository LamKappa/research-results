import StaticCore.Fundamentals

namespace OnlineRTSP.Network

abbrev Edge (V : Type) := V × V
abbrev Graph (V : Type) := List (Edge V)

structure Marking (V : Type) where
  label : V → V
  free : List V

variable {V : Type} (vs roots : List V) (r : V)

/-- One class contains all prescribed roots. Every other class has a
    distinct active name and contains at least one actual vertex. -/
structure Recognized (p : Marking V) : Prop where
  root : r ∈ roots
  included : roots ⊆ vs
  rootLabel : ∀ u ∈ roots, p.label u=r
  distinct : p.free.Nodup
  excluded : r ∉ p.free
  cover : ∀ u ∈ vs, p.label u=r ∨ p.label u ∈ p.free
  used : ∀ k ∈ p.free, ∃ u ∈ vs, p.label u=k

def Within (vs : List V) (e : Edge V) := e.1 ∈ vs ∧ e.2 ∈ vs
def different (p : Marking V) (e : Edge V) := p.label e.1 ≠ p.label e.2

def complete (vs : List V) : Graph V :=
  vs.flatMap fun i => vs.map (Prod.mk i)

theorem in_complete {vs : List V} {e : Edge V} : e ∈ complete vs ↔ Within vs e := by
  rcases e with ⟨i,j⟩
  simp only [complete,Within,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  grind

variable [DecidableEq V]

def startLabels (vs roots : List V) (r : V) : Marking V :=
  ⟨fun v => if v ∈ roots then r else v,vs.filter (fun v => decide (v ∉ roots))⟩

theorem start_valid {vs roots : List V} {r : V} (x : r ∈ roots) (h : roots ⊆ vs) (v : vs.Nodup) :
    Recognized vs roots r (startLabels vs roots r) := by
  refine ⟨x,h,?_,v.filter _,?_,?_,?_⟩
  · intro u m;simp [startLabels,m]
  · simp [startLabels,x]
  · intro u m
    by_cases e : u ∈ roots
    · left;simp [startLabels,e]
    · right;simp [startLabels,e,m]
  · intro u m
    have p := List.mem_filter.mp m
    exact ⟨u,p.1,by simp [startLabels,of_decide_eq_true p.2]⟩

def lose (r : V) (p : Marking V) (e : Edge V) :=
  if p.label e.1=r then p.label e.2 else p.label e.1
def keep (r : V) (p : Marking V) (e : Edge V) :=
  if p.label e.1=r then p.label e.1 else p.label e.2

def link (r : V) (p : Marking V) (e : Edge V) : Marking V :=
  ⟨fun v => if p.label v=lose r p e then keep r p e else p.label v,
    p.free.erase (lose r p e)⟩

variable {vs roots r}
theorem lose_free {p : Marking V} (ok : Recognized vs roots r p)
    {e : Edge V} (inRange : Within vs e) (d : different p e) :
    lose r p e ∈ p.free ∧ lose r p e ≠ keep r p e ∧ lose r p e ≠ r ∧
      (keep r p e=r ∨ keep r p e ∈ p.free) := by
  have a := ok.cover _ inRange.1
  have b := ok.cover _ inRange.2
  unfold different at d
  unfold keep lose;grind

theorem linked {p : Marking V} (ok : Recognized vs roots r p)
    {e : Edge V} (inRange : Within vs e) (d : different p e) :
    Recognized vs roots r (link r p e) ∧ (link r p e).free.length+1=p.free.length := by
  obtain ⟨old,ne,nr,rep⟩ := lose_free ok inRange d
  have om (x : V) : x ∈ (link r p e).free ↔ x ∈ p.free ∧ x ≠ lose r p e := by
    have z := List.perm_cons_erase old
    have sub := z.mem_iff (a:=x)
    have past := (List.nodup_cons.mp (z.nodup_iff.mp ok.distinct)).1
    simp only [link]
    rw [List.mem_cons] at sub
    grind
  have cnt := (List.perm_cons_erase old).length_eq
  rw [List.length_cons] at cnt
  refine ⟨⟨ok.root,ok.included,?_,ok.distinct.erase _,?_,?_,?_⟩,cnt.symm⟩
  · intro u v
    have eq := ok.rootLabel _ v;unfold link;simp [eq,Ne.symm nr]
  · intro v;exact ok.excluded ((om _).mp v).1
  · intro u m
    rw [om];have k := ok.cover u m;unfold link;grind
  · intro k m
    obtain ⟨a,b⟩ := (om _).mp m
    obtain ⟨u,v,l⟩ := ok.used k a
    exact ⟨u,v,by simp [link,l,b]⟩

theorem remains_different (r : V) (p : Marking V) (e f : Edge V)
    (h : different (link r p e) f) : different p f := by
  unfold different link at h
  unfold different
  grind

def menu (vs : List V) (p : Marking V) :=
  (complete vs).filter fun e => decide (p.label e.1 ≠ p.label e.2)

theorem selectable {p : Marking V} {e : Edge V} :
    e ∈ menu vs p ↔ Within vs e ∧ different p e := by
  simp only [menu,List.mem_filter,in_complete,decide_eq_true_eq,different]

theorem menu_has {p : Marking V} (ok : Recognized vs roots r p) (alive : p.free ≠ []) :
    menu vs p ≠ [] := by
  have point : ∃ k, k ∈ p.free := by
    cases h : p.free with
    | nil => contradiction
    | cons k l => exact ⟨k,.head _⟩
  obtain ⟨k,m⟩ := point
  obtain ⟨a,h,eq⟩ := ok.used k m
  have d : different p (a,r) := by
    change p.label a≠p.label r
    rw [eq,ok.rootLabel r ok.root]
    exact fun e => ok.excluded (e ▸ m)
  have z := selectable.mpr ⟨⟨h,ok.included ok.root⟩,d⟩
  intro e;rw [e] at z;contradiction

end OnlineRTSP.Network
