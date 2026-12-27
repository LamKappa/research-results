import Candidate.Offline2087.Descendants
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network Payment Price Offer
variable {V : Type} [DecidableEq V]
theorem parent {l : Graph V} (h : (l.map Prod.snd).Nodup) (v : V) :
    indeg v l ≤ 1 := by
  have none (g : Graph V) (z : v ∉ g.map Prod.snd) : indeg v g=0 := by
    induction g with
    | nil => rfl
    | cons e l ih =>
      have a : v ≠ e.2 := by intro n;rw [List.map_cons,n] at z;exact z (.head _)
      have b : v ∉ l.map Prod.snd := fun t => z (.tail _ t)
      rw [indeg,ite_eq_right a,ih b]
  induction l with
  | nil => exact Nat.zero_le _
  | cons e l ih =>
    obtain ⟨q,k⟩ := List.nodup_cons.mp h
    rw [indeg];split
    · next t => rw [none _ (by rw [t];exact q)];decide
    · rw [Nat.zero_add];exact ih k

def height (f : Offer.Flow V) (a : Tape V) (x : V) (j : Nat) :=
  low f.vs (late a j) (fun y => values (f.Y y) j) x

def panel (f : Offer.Flow V) (a : Tape V) : BranchRow V where
  arcs := a
  start i := first i.1.tag (height f a (orient i).2)
  lower i := height f a (orient i).2

variable {f : Offer.Flow V} {a : Tape V} {L : Layers V}
theorem height_bounds (full : ∀ x, x ∈ f.vs) (a : Tape V) (x : V) (j : Nat) :
    0 ≤ height f a x j ∧ height f a x j ≤ values (f.Y x) j := by
  refine ⟨?_,low_cost full _ (here ..)⟩
  exact (value_unit (f.Y (chosen f.vs (late a j) (fun y => values (f.Y y) j) x)) j).1

theorem up (d : f.Data) (all : ∀ x, x ∈ f.vs) (a : Tape V) (v : V) {j k : Nat}
    (lo : j≤k) (hi : k<3) : height f a v j ≤ height f a v k := by
  apply low_mono all (fewer a lo) _ (here ..)
  intro x
  obtain ⟨p,q⟩ := d.order x (all x)
  have t : j=0 ∨ j=1 ∨ j=2 := by omega
  have u : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases t with rfl|rfl|rfl <;> rcases u with rfl|rfl|rfl <;> grind

theorem panel_sound (d : f.Data) (all : ∀ v, v ∈ f.vs) (stages : L.slots=f.labels)
    (g : L.Routed a) : (f.assign (panel f a)).Sound := by
  have l (i) (m : i ∈ a) : i.1.tag ≤ 3 := d.bands _ (by rw [←stages];exact (g.details m).1)
  have val (i) (m : i ∈ a) := first_spec i.1.tag (l _ m) (height f a (orient i).2)
  refine ⟨fun x => d.order x (all x),l,fun i m => (val i m).1,?_,?_,?_⟩
  · intro j hj keep
    refine ⟨fun x => value_unit _ _,?_,?_,?_⟩
    · intro v
      apply parent
      change ((a.map orient).map Prod.snd).Nodup
      rw [List.map_map];exact g.simple
    · intro i _ _;exact height_bounds all a (orient i).2 j
    · intro i _ _ v
      change height f a (orient i).2 j < values (f.Y (orient i).2) j at v
      obtain ⟨e,t,u,w⟩ := descending all v
      obtain ⟨i',m,k,rfl⟩ := late_mem.mp t
      exact ⟨i',m,decide_eq_true k,u,w⟩
  · intro j hj keep
    refine ⟨fun x => f.law_Y all x j,?_⟩
    intro i _ _
    let x := chosen f.vs (late a j) (fun y => values (f.Y y) j) (orient i).2
    exact f.law_Y all x j
  · intro i m j k
    exact Rat.le_antisymm ((val i m).2.1 _ k) (height_bounds all a _ j).1

theorem ready_at (d : f.Data) (all : ∀ v, v ∈ f.vs) (stages : L.slots=f.labels)
    (g : L.Routed a) {i : ArcId V} (m : i ∈ a) {j : Nat}
    (lo : (panel f a).start i ≤ j) (late : j<i.1.tag) :
    0<height f a (orient i).2 j := by
  have k := d.bands _ (by rw [←stages];exact (g.details m).1)
  let p := height f a (orient i).2
  have l : first i.1.tag p ≤ j := lo
  have u := (first_spec _ k p).2.2 (show first i.1.tag p<i.1.tag by omega)
  have v : p (first i.1.tag p) ≤ p j := up d all _ _ l (by omega)
  change 0<p j;grind

theorem positiveBelow {j : Nat} {x y : V} (all : ∀ v, v ∈ f.vs)
    (p : 0<height f a x j) (t : below (late a j) x y=true) :
    0<values (f.Y y) j := by
  have k : height f a x j ≤ values (f.Y y) j := low_cost all _ t
  grind
end Offline2087.Channel
