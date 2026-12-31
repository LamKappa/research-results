import RP.SF167.DeskJoin
namespace R67.Net.Band
noncomputable section
open Finset
open scoped Classical
open Collection ForestDP
variable {V E D : Type} [QCode V] [QCode E] [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p q : V → ℚ} {k m n : ℕ}
namespace Desk
variable {h f e : Claim V E}


def attach (g : Net V E D) (p : V → ℚ) (X : Finset V) (h : Claim V E)
    (y v : V) (f : Claim V E) : Claim V E :=
  let e := side g p (X ∪ h.names) y v f
  ⟨h.items ∪ e.items,h.names ∪ e.names⟩

theorem append_arc (hp : ∀ v, 0 ≤ p v) (hb : peak p L ≤ b)
    (hh : Valid g N p L x X a h) (hy : y ∈ X) (hf : Ready g N p L y v c f) :
    Valid g N p L x (insert v X) (a+(c+margin b)) (attach g p X h y v f) := by
  let e := side g p (X ∪ h.names) y v f
  obtain ⟨he,hs,⟨u,hu,hw⟩,hc⟩ := side_ready hp hb (mem_union_left h.names hy) hf
  have hd : Disjoint h.names e.names :=
    disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp (hs h₂)).2 (mem_union_right _ h₁))
  refine ⟨union_subset hh.sub he, union_subset hh.small ((hs.trans sdiff_subset).trans hf.small),?_,?_⟩
  · intro z hz
    change z ∈ insert v X ∪ (h.names ∪ e.names) at hz
    have ha : z ∈ X ∪ h.names ∨ z ∈ insert v e.names := by simp at hz ⊢;tauto
    rcases ha with h1|h1
    · exact g.lift_walk (hh.links _ h1) subset_union_left
    have h2 : g.walk e.items z v := by
      rcases mem_insert.mp h1 with rfl|h'
      · exact g.walk_self _ _
      exact hw _ (mem_insert_of_mem h')
    exact g.walk_trans (g.lift_walk (hh.links u hu) subset_union_left)
      (g.lift_walk (g.walk_trans (hw _ (mem_insert_self _ _)) (g.walk_symm h2)) subset_union_right)
  · change net p (h.names ∪ e.names) (g.bill (h.items ∪ e.items)) ≤ _
    refine le_trans ?_ ((net_sum hd p (g.bill h.items) (g.bill e.items)).trans_le
      (add_le_add hh.cost hc))
    exact sub_le_sub (g.union_le _ _) le_rfl

def accept (h : Claim V E) (A : Finset V) : Claim V E :=
  ⟨h.items,h.names ∪ A⟩

omit [Fintype V] in
omit [QCode V] [QCode E] in
theorem accept_ok (hh : Valid g N p L x X a h) (hd : Disjoint L H) :
    Valid g N p (L ∪ H) x X (net p (X ∩ H) a) (accept h (X ∩ H)) := by
  refine ⟨hh.sub,union_subset_union hh.small inter_subset_right,?_,?_⟩
  · intro z hz
    exact hh.links z ((union_subset subset_union_left
      (union_subset subset_union_right (inter_subset_left.trans subset_union_left))) hz)
  · change net p (h.names ∪ (X ∩ H)) (g.bill h.items) ≤ _
    have hc := hh.cost
    unfold debit net at hc
    unfold net
    rw [value_sum (hd.mono hh.small inter_subset_right)]
    linarith only [hc]

def shrink (g : Net V E D) (h : Claim V E) := trimmed g h

def inspect (g : Net V E D) (p : V → ℚ) (h : Claim V E) := gains g (shrink g h).items p

theorem inspect_ok (hp : ∀ v, 0 ≤ p v)
    (hv : Valid g N p L x {x,y} a h) (hn : inspect g p h = ∅) :
    Ready g N p L x y a (shrink g h) := by
  have hf := (trimming g h).2.1
  refine ⟨hv.trim,hf,fun he => ?_⟩
  have hh : (inspect g p h).Nonempty := (found_gain g hf hp).mpr he
  exact hh.ne_empty hn

theorem inspect_gain (hv : Valid g N p L x {x,y} a h)
    (hi : (G,S) ∈ inspect g p h) : g.Gain N p G S := by
  have he : g.Gain (shrink g h).items p G S := (mem_filter.mp hi).2
  exact ⟨he.1.trans hv.trim.sub,he.2⟩
end Desk
end
end R67.Net.Band
