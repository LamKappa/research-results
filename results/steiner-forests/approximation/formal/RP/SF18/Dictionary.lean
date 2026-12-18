import RP.SF18.Execution
import RP.Relay.Users
namespace RSF
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {i j : Mask D} {d : D}

namespace Net

def labels (g : Net V E D) (P : Finset E) (h : History E) :=
  univ.image (g.word (g.records h P 0).get)

def activeD (i : Mask D) := univ.filter fun d => i d ≠ 0
def death (g : Net V E D) (P : Finset E) (h : History E) (d : D) :=
  g.untilJoined h P (g.ask d).1 (g.ask d).2
def lastVisit (g : Net V E D) (P : Finset E) (h : History E) (i : Mask D) :=
  let T := (activeD i).image (g.death P h)
  if ht : T.Nonempty then T.max' ht else 0

theorem hits {a : Fin (g.records h P 0).length} :
    g.word (g.records h P 0).get a ∈ g.labels P h :=
  mem_image_of_mem _ (mem_univ _)

theorem exposure_iff :
    0 < g.publicTime P h i ↔ i ∈ g.labels P h := by
  unfold publicTime exposure labels
  constructor
  · intro hx
    by_contra h'
    have hh : fiber univ (g.word (g.records h P 0).get) i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨hm,he⟩ := mem_filter.mp hv
      exact h' (mem_image.mpr ⟨v,hm,he⟩)
    simp [hh] at hx
  · intro hi
    obtain ⟨a,ha,he⟩ := mem_image.mp hi
    exact sum_pos (fun j _ => (Stamp.pos _)) ⟨a,mem_filter.mpr ⟨ha,he⟩⟩

theorem label_ne (hh : g.Progress P g.cost h) (hi : i ∈ g.labels P h) : i ≠ 0 := by
  obtain ⟨a,ha,he⟩ := mem_image.mp hi
  rw [←he]
  exact (g.ledger_funded hh).active a ha

theorem activeD_nonempty (hh : g.Progress P g.cost h) (hi : i ∈ g.labels P h) :
    (activeD i).Nonempty := by
  by_contra he
  apply label_ne hh hi
  funext d
  by_contra hn
  exact he ⟨d,mem_filter.mpr ⟨mem_univ _,hn⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem after_user (hid : i d ≠ 0) :
    g.death P h d ≤ g.lastVisit P h i := by
  have ht := mem_image_of_mem (g.death P h) (show d ∈ activeD i from
    mem_filter.mpr ⟨mem_univ _,hid⟩)
  unfold lastVisit
  dsimp only
  rw [dite_eq_left (show ((activeD i).image (g.death P h)).Nonempty from ⟨_,ht⟩)]
  exact le_max' _ _ ht

theorem by_word_sum (d : D) :
    ∑ i ∈ (g.labels P h).filter (fun i => i d ≠ 0), g.publicTime P h i =
       timeOn univ (g.word (g.records h P 0).get) (duration (g.records h P 0).get) d := by
  unfold publicTime exposure timeOn
  rw [sum_counted]
  congr 1
  ext j
  simp only [counted,mem_filter,mem_univ,true_and]
  exact and_iff_right hits

theorem labels_sum (hh : g.Progress P g.cost h) :
    ∑ i ∈ g.labels P h, g.publicTime P h i = g.volume h P := by
  rw [←g.sum_public hh]
  apply sum_subset (subset_univ _)
  intro i _ hi
  exact le_antisymm (le_of_not_gt fun e => hi (exposure_iff.mp e)) (g.public_nn ..)

theorem alive_label (hh : g.Progress P g.cost h) (hv : 0 < g.volume h P) :
    (g.labels P h).Nonempty := by
  by_contra hn
  rw [←labels_sum hh,not_nonempty_iff_eq_empty.mp hn,sum_empty] at hv
  exact (lt_irrefl _ hv)

def sheet (g : Net V E D) (P : Finset E) (h : History E)
    (hp : (g.labels P h).Nonempty) (far : Mask D → Bool) : Relay.Desk (Mask D) where
  keys := g.labels P h
  y := g.publicTime P h
  positive _ := exposure_iff.mpr
  active := hp
  far := far

def wall (g : Net V E D) (P : Finset E) (h : History E)
    (hp : (g.labels P h).Nonempty) (far : Mask D → Bool) (rep : Mask D → D) :
    Relay.Users (Mask D) D :=
  ⟨g.sheet P h hp far,fun i d => decide (i d ≠ 0),rep,g.lastVisit P h,g.death P h⟩

theorem statistics (hh : g.Progress P g.cost h) {hp : (g.labels P h).Nonempty}
    {rep : Mask D → D} (hr : ∀ i ∈ g.labels P h, i (rep i) ≠ 0) (far : Mask D → Bool) :
    (g.wall P h hp far rep).Sound := by
  refine ⟨fun i hi => decide_eq_true (hr i hi),?_,?_⟩
  · intro d
    simpa only [Relay.Users.words,wall,sheet,decide_eq_true_eq,death] using
      ((by_word_sum (g:=g) (P:=P) (h:=h) d).trans (g.cumulative hh d))
  · intro _ _ _ h
    exact after_user (of_decide_eq_true h)

end Net
end
end RSF

