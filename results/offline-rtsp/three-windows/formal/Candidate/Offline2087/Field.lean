import Candidate.Offline2087.Saving
import Candidate.Offline2087.IslandCode
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

structure Field (C V : Type) where
  vs : List V
  labels : List C
  d : Space V
  due : V → C

section Data
variable {C V : Type} [DecidableEq C] [DecidableEq V]
    (f : Field C V) (S : Side V) (p : Post C V) (g : Routes C V)
def select {A : Type} (l : List (C × A)) (i : C) :=
  (l.filter (fun v => decide (v.1=i))).map Prod.snd
def pins (p : Post C V) := select p
def paint (g : Routes C V) := select g
def rank (i : C) := f.labels.idxOf i
def land := f.vs.filter S
def suffix (i : C) :=
  sumOn g (fun v => if rank f i≤rank f v.1 then fare f.d v.2 else 0)
def total := amount f.d g
def spentBefore (i : C) := total f g - suffix f g i

structure Regular : Prop where
  pts : ∀ x, x ∈ f.vs
  nd : f.vs.Nodup
  colors : ∀ i, i ∈ f.labels
  clean : f.labels.Nodup

def Serves (x : V) :=
  ∃ i, rank f (f.due x) ≤ rank f i ∧ x ∈ offered (pins p) (paint g) i

structure Legal : Prop where
  posts : ∀ u∈p, S u.2=true
  roads : ∀ e∈g, S e.2.1=true ∧ S e.2.2=true
  served : ∀ x, S x=true → Serves f p g x
  connected : ∀ i, attached (pins p i) (paint g i)
  odd : ∀ i x, Network.odd x (paint g i)=true → x ∈ pins p i

structure Fits (f : Field C V) (S : Side V) (p : Post C V) (g h : Routes C V) : Prop where
  valid : Legal f S p h
  parity : ∀ i x, Network.odd x (paint h i)=Network.odd x (paint g i)
  links : ∀ i x, x ∈ pins p i → ∀ y, y ∈ pins p i →
    Linked (paint g i) x y → Linked (paint h i) x y

def Attains (f : Field C V) (g h : Routes C V) (γ : Rat) :=
  ∀ i, suffix f h i ≤ γ*total f g-spentBefore f g i
end Data

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {f : Field C V} {g h b : Routes C V} {S T : Side V} {p q : Post C V}
    {i j : C} {x y : V} {e : C × Edge V} {u : Edge V} {r : C × V}
    {K Q : Nat} {A B : Rat}

omit [DecidableEq V] in
theorem select_iff {A : Type} {l : List (C × A)} {a : A} :
    a ∈ select l i ↔ (i,a)∈l := by
  simp only [select,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u,v⟩,⟨m,a'⟩,b⟩;dsimp only at a' b;rw [←a',←b];exact m
  · exact fun m => ⟨(i,a),⟨m,rfl⟩,rfl⟩

omit [DecidableEq V] in
theorem has_pin : x ∈ pins p i ↔ (i,x)∈p := select_iff
omit [DecidableEq V] in
theorem painted : u ∈ paint g i ↔ (i,u)∈g := select_iff

omit [DecidableEq V] in
theorem select_join {A : Type} (a b : List (C × A)) (i : C) :
    select (a++b) i=select a i++select b i := by
  rw [select,List.filter_append,List.map_append];rfl

omit [DecidableEq V] in
theorem paint_join (a b : Routes C V) (i : C) :
    paint (a++b) i=paint a i++paint b i := select_join ..

omit [DecidableEq V] in
theorem paint_size (g : Routes C V) (i : C) : (paint g i).length≤g.length := by
  rw [paint,select,List.length_map];exact List.length_filter_le ..

omit [DecidableEq C] [DecidableEq V] in
theorem in_land (a : Regular f) : x∈land f S ↔ S x=true := by simp [land,a.pts]

theorem Legal.mark (h : Legal f S p g) (k : x∈Blocks.pins p i) : S x=true :=
  h.posts (i,x) (has_pin.mp k)

theorem Legal.onroute (h : Legal f S p g) (k : u∈paint g i) :
    S u.1=true ∧ S u.2=true := h.roads (i,u) (painted.mp k)

theorem Legal.inside (h : Legal f S p g) (a : Regular f) :
    Rent.localIn (land f S) g := fun e t =>
  ⟨(in_land a).mpr (h.roads e t).1,(in_land a).mpr (h.roads e t).2⟩

theorem Legal.live (h : Legal f S p g) (k : x∈offered (pins p) (paint g) i) :
    ∃ v, v∈pins p i := by
  rcases List.mem_append.mp k with t|t
  · exact ⟨_,t⟩
  apply Classical.byContradiction
  intro m
  have a := constant_of_attached (h.connected i) (S:=fun _ => false)
    (fun v q => False.elim (m ⟨v,q⟩)) (fun _ _ => rfl) x t
  contradiction

theorem Legal.presence (h : Legal f S p g) (t : S x=true) : ∃ r ∈ p, S r.2=true := by
  obtain ⟨i,_,m⟩ := h.served x t
  obtain ⟨v,j⟩ := h.live m
  exact ⟨(i,v),has_pin.mp j,h.mark j⟩

theorem Legal.fits (h : Legal f S p g) : Fits f S p g g :=
  ⟨h,fun _ _ => rfl,fun _ _ _ _ _ k => k⟩
theorem Fits.trans (a : Fits f S p g h) (k : Fits f S p h b) : Fits f S p g b :=
  ⟨k.valid,fun i x => (k.parity i x).trans (a.parity i x),
    fun i x u y v z => k.links i x u y v (a.links i x u y v z)⟩

end Offline2087.Blocks
