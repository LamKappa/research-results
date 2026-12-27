import Candidate.Offline2087.Field
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type} [DecidableEq C] [DecidableEq V]
    (f : Field C V) (S : Side V) (p : Post C V) (g : Routes C V)
def avail (x : V) :=
  f.labels.any fun i => decide (rank f (f.due x)≤rank f i) &&
    decide (x∈offered (pins p) (paint g) i)
def fixed (i : C) :=
  (vertices (paint g i)).all fun x => (pins p i).any (Island.side (paint g i) x)
def odds (i : C) :=
  f.vs.all fun x => !(Network.odd x (paint g i)) || decide (x ∈ pins p i)
def examine :=
  (p.all (fun v => S v.2) && g.all (fun e => S e.2.1 && S e.2.2)) &&
    ((land f S).all (avail f p g) && f.labels.all (fun i => fixed p g i && odds f p g i))
def symbol (x : C × V) := Network.odd x.2 (paint g x.1)
def connection (x y : C × V) := Island.side (paint g x.1) x.2 y.2

variable {f S p g} {i : C} {x : V}

theorem touch_root {a : Graph V} {l : List V} (h : attached l a) (m : x ∈ vertices a) :
    ∃ y ∈ l, Linked a x y := by
  apply Classical.byContradiction;intro z
  have out (v) (u : v∈l) : Island.side a x v=false :=
    Bool.eq_false_iff.mpr (fun t => z ⟨_,u,Island.iff_link.mp t⟩)
  have c := constant_of_attached (S:=fun v => !(Island.side a x v)) h
    (fun v t => by rw [out v t];rfl)
    (fun e m => by dsimp only;rw [Island.same _ _ e m]) _ m
  rw [Island.self] at c;contradiction

theorem attached_iff {a : Graph V} {l : List V} :
    attached l a ↔ ∀ x∈vertices a, ∃ y∈l, Linked a x y := by
  refine ⟨fun h _ m => touch_root h m,?_⟩
  intro t X b c e m
  obtain ⟨y,k,u⟩ := t _ (endpoints _ _ m).1
  have p := (u X c).trans (b y k)
  exact ⟨p,(c _ m).symm.trans p⟩

omit [DecidableEq V] in
theorem served_iff (w : Regular f) :
    Serves f p g x ↔ ∃ i ∈ f.labels, rank f (f.due x)≤rank f i ∧
      x∈offered (pins p) (paint g) i :=
  ⟨fun ⟨i,k⟩ => ⟨i,w.colors i,k⟩,fun ⟨i,_,k⟩ => ⟨i,k⟩⟩

theorem examine_iff (w : Regular f) : examine f S p g=true ↔ Legal f S p g := by
  have k (i) : fixed p g i=true ↔ attached (pins p i) (paint g i) := by
    rw [attached_iff];simp only [fixed,List.all_eq_true,List.any_eq_true,Island.iff_link]
  have z (i) : odds f p g i=true ↔ ∀ x, Network.odd x (paint g i)=true → x∈pins p i := by
    simp only [odds,List.all_eq_true,w.pts,true_implies,Bool.or_eq_true,decide_eq_true_eq]
    grind
  have t (x) : avail f p g x=true ↔ Serves f p g x := by
    rw [served_iff w];simp only [avail,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  simp only [examine,Bool.and_eq_true,List.all_eq_true,in_land w,t,k,z,w.colors,true_implies]
  exact ⟨fun ⟨⟨a,b⟩,u,v⟩ => ⟨a,b,u,fun i => (v i).1,fun i => (v i).2⟩,
    fun h => ⟨⟨h.posts,h.roads⟩,h.served,fun i => ⟨h.connected i,h.odd i⟩⟩⟩

def profile (p : Post C V) (g : Routes C V) :=
  (p.map (symbol g),(p.map fun x => p.map (connection g x)))

theorem mapped {A B : Type} {l : List A} {f h : A → B} (m : l.map f=l.map h)
    {u : A} (n : u∈l) : f u=h u := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    obtain ⟨v,w⟩ := List.cons.inj m
    rcases List.mem_cons.mp n with rfl|a
    · exact v
    · exact ih w a

theorem Legal.represent {h : Routes C V} (v : Legal f S p g) (u : Legal f S p h)
    (eq : profile p g=profile p h) : Fits f S p g h := by
  obtain ⟨e,b⟩ := Prod.mk.inj eq
  refine ⟨u,?_,?_⟩
  · intro i x
    by_cases m : x ∈ pins p i
    · exact (mapped e (has_pin.mp m)).symm
    · have t := u.odd i x;have q := v.odd i x;grind
  · intro i x a y m t
    have k := mapped (mapped b (has_pin.mp a)) (has_pin.mp m)
    change Island.side (paint g i) x y=Island.side (paint h i) x y at k
    exact Island.iff_link.mp (k.symm.trans (Island.iff_link.mpr t))
end Offline2087.Blocks
