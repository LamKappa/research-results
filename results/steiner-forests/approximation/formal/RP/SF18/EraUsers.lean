import RP.SF18.RecordClock
namespace RSF
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C : Finset V}


def waits (g : Net V E D) (r : Era V E) (d : D) :=
  ¬g.walk r.old (g.ask d).1 (g.ask d).2
def place (g : Net V E D) (r : Era V E) (d : D) :=
  g.overlay.block r.cmp (g.ask d).1
def positions (g : Net V E D) (r : Era V E) (d : D) : Finset (Finset V) :=
  {(g.block r.old (g.ask d).1),g.block r.old (g.ask d).2}
def word (g : Net V E D) (U : Finset V) : Mask D := g.sig (Net.tag U)
def pendingSet (g : Net V E D) (r : Era V E) (C : Finset V) (d : D) : Bit :=
  if waits g r d ∧ place g r d=C then 1 else 0
def clusters (g : Net V E D) (r : Era V E) :=
  r.names.image (g.overlay.block r.cmp)
def holder (g : Net V E D) (r : Era V E) (U : Finset V) :=
  if he : ∃ d, word g U d ≠ 0 then place g r he.choose else ∅
def localRows (g : Net V E D) (r : Era V E) (C : Finset V) :=
  (g.active r.old).filter fun U => holder g r U = C

omit [DecidableEq V] [Fintype V] in
theorem prior_wait (hb : r.old ⊆ q.old) (hq : waits g q d) : waits g r d :=
  fun he => hq (g.lift_walk he hb)

theorem pendingSet_iff : pendingSet g r C d ≠ 0 ↔ waits g r d ∧ place g r d = C := by
  simp [pendingSet]

theorem appears (h : waits g r d) :
    (g.active r.old).filter (fun U => word g U d ≠ 0) = positions g r d := by
  unfold word
  rw [Net.named_blocks,ite_eq_right h]; rfl

theorem on_row (hu : U ∈ g.active r.old) :
    word g U d ≠ 0 ↔ waits g r d ∧ U ∈ positions g r d := by
  have he : (word g U d ≠ 0) ↔ U ∈ (g.active r.old).filter (fun U => word g U d ≠ 0) :=
    ⟨fun h => mem_filter.mpr ⟨hu,h⟩,fun h => (mem_filter.mp h).2⟩
  rw [he]
  by_cases hn : waits g r d
  · rw [appears hn,and_iff_right hn]
  · change U ∈ ((g.active r.old).filter (fun U => g.sig (Net.tag U) d ≠ 0)) ↔ _
    rw [Net.named_blocks,ite_eq_left (not_not.mp hn)]
    simp [hn]

theorem user (hu : U ∈ g.active r.old) : ∃ d, word g U d ≠ 0 := by
  by_contra! hn
  exact g.active_need hu (funext hn)

theorem at_site (h : waits g r d) (hu : U ∈ positions g r d) :
    U ∈ g.active r.old ∧ word g U d ≠ 0 :=
  mem_filter.mp ((appears h).symm ▸ hu)

theorem two_positions (h : waits g r d) : (positions g r d).card = 2 := by
  have hn := mt g.block_eq.mp h
  simp [positions,hn]

theorem local_end (hr : Sound g r) (h : waits g r d) (hu : U ∈ positions g r d) :
    ∃ v ∈ U, g.pending r.old v ∧ g.overlay.block r.cmp v = place g r d := by
  have ho : g.openPair r.old (g.ask d).1 (g.ask d).2 := ⟨h,d,Or.inl rfl⟩
  rcases mem_insert.mp hu with h1|h1
  · rw [h1]
    exact ⟨_,g.block_self _ _,⟨_,ho⟩,rfl⟩
  · rw [mem_singleton.mp h1]
    exact ⟨_,g.block_self _ _,⟨_,g.open_flip ho⟩,
      g.overlay.block_eq.mpr (g.overlay.walk_symm (hr.2.1 d))⟩

theorem common (hr : Sound g r) (hu : U ∈ g.active r.old)
    (hd : word g U d ≠ 0) (he : word g U e ≠ 0) : place g r d = place g r e := by
  obtain ⟨h1,h2⟩ := (on_row hu).mp hd
  obtain ⟨h3,h4⟩ := (on_row hu).mp he
  obtain ⟨x,hx,hp,ha⟩ := local_end hr h1 h2
  obtain ⟨y,hy,hq,hb⟩ := local_end hr h3 h4
  have hw := hr.2.2 x hp y hq (g.same_part (mem_filter.mp hu).1 hx hy)
  exact ha.symm.trans ((g.overlay.block_eq.mpr hw).trans hb)

theorem holder_eq (hr : Sound g r) (hu : U ∈ g.active r.old)
    (hd : word g U d ≠ 0) : holder g r U = place g r d := by
  rw [holder,dite_eq_left (user hu)]
  exact common hr hu (user hu).choose_spec hd

end Era
end
end RSF

