import RP.SF165.Supply.Paths
import RP.SF165.Supply.Forest

/-! An unanchored endpoint cannot reach a pivot using edges which
avoid the protected material. Ordinary laminarity makes the whole
internal component of that endpoint available on this test. -/
namespace R65.Supply.Pins
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word sumOver sums nonnegative_sum frozen residual_price label_bill)
open R67.Net (tag)
open R65.Supply.Transport (Trace Frame)
open scoped Classical
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F A W : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {U J : Finset V} {x v z : V} {e : E} {d : D} {r : Era V E}
    {i j : Mask D} {I B S : Finset (Mask D)} {Y₀ : Finset (V × V)}
    {s : Mask D → ℚ} {τ : ℚ} {b : ListOf D} {full : Bool}

open R67.Era (Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub profile profile_total classify)
open R67.Era.Season (Scene timely)
variable [q₀ : R67.Era.Season.Precision] {c : Scene g P F h Y T}
    {L : Finset E} {α : Mask D → Bool} {z₀ : Finset V → ℚ} {o : Occ V E}

open R67.Era (count parent_part)

variable {a : Batch g P F h Y T s b full H}

variable {Z M : Finset E} {X : Finset V}

def Witnessed (g : Net V E D) (T : Finset (Era V E)) (R : Finset D) (Z : Finset E) :=
  ∀ e ∈ Z, ∃ o ∈ book g T,g.jump (tag o.2) e≠0 ∧ ¬avoids g R o.2

section
omit [QCode V] [QCode E] [QCode D] [DecidableEq D]

theorem Witnessed.no_inside (hz : Witnessed g T R Z) (c : Scene g P F h Y T)
    (ho : o ∈ book g T) (hx : avoids g R o.2) (he : e ∈ Z)
    (h₁ : (g.ends e).1 ∈ o.2) (h₂ : (g.ends e).2 ∈ o.2) : False := by
  obtain ⟨p,hp,hj,hn⟩ := hz _ he
  obtain ⟨hr,hu⟩ := at_book.mp ho
  obtain ⟨hq,hv⟩ := at_book.mp hp
  have hi : ∃ x,x ∈ o.2 ∧ x ∈ p.2 := by
    by_contra! h
    exact hj (by simp [R67.Net.jump,tag,h _ h₁,h _ h₂])
  obtain ⟨x,hx₁,hx₂⟩ := hi
  rcases le_total o.1.finish p.1.finish with h|h
  · have hs := Era.inside_block (c.clock.nested hr hq h).1 (parent_part hu) (parent_part hv) hx₁ hx₂
    exact hj (by simp [R67.Net.jump,tag,hs h₁,hs h₂])
  have hs := Era.inside_block (c.clock.nested hq hr h).1 (parent_part hv) (parent_part hu) hx₂ hx₁
  exact hn fun x hv he => hx x hv (hs he)

omit q₀ [Fintype D] [Fintype V] [DecidableEq V] in
theorem anchor.along (ha : anchor g P W X x) (hw : W ⊆ A) : anchor g P A X x := by
  obtain ⟨v,hv,h⟩ := ha
  exact ⟨v,hv,g.lift_walk h (union_subset_union (Subset.refl P) hw)⟩

omit q₀ [Fintype D] [Fintype V] [DecidableEq V] in
theorem carried_mono (hw : W ⊆ A) : carried g P W X ⊆ carried g P A X :=
  fun _ he =>
    mem_filter.mpr ⟨hw (mem_filter.mp he).1,(mem_filter.mp he).2.along hw⟩

omit q₀ [Fintype D] [Fintype V] [DecidableEq V] in
theorem carried_into : carried g P W X ⊆ W := filter_subset ..

def isolated (g : Net V E D) (P W : Finset E) (X U : Finset V) (v : V) : Bit :=
  if anchor g P W X v then 0 else tag U v

omit q₀ [Fintype D] [Fintype V] in
theorem same_if (hw : g.walk (P ∪ W) x z) (he : tag U x=tag U z) :
    isolated g P W X U x=isolated g P W X U z := by
  rw [isolated,isolated,anchor_iff hw,he]

theorem leftover (c : Scene g P F h Y T) (hz : Witnessed g T R Z)
    (ho : o ∈ book g T) (hx : avoids g R o.2)
    (hv : x ∈ o.2) (ha : ¬anchor g P (A \ Z) (g.important R) x)
    (hw : g.walk (P ∪ A) x z) (hn : z ∉ o.2) :
    ∃ e ∈ g.crossingSet A (tag o.2),e ∉ carried g P (A \ Z) (g.important R) := by
  by_contra! hs
  let l := isolated g P (A \ Z) (g.important R) o.2
  have hp := frozen c.clock (at_book.mp ho).1 (at_book.mp ho).2
  have hc : g.closed (P ∪ A) l := by
    intro e he
    rcases mem_union.mp he with h|h
    · exact same_if (g.walk_edge (mem_union_left _ h)) (hp _ h)
    by_cases h₀ : g.jump (tag o.2) e=0
    · have heq := sub_eq_zero.mp h₀
      have hi := R67.Net.tagged.mp heq
      by_cases hu : (g.ends e).1 ∈ o.2
      · have h₁ : e ∉ Z := fun he => hz.no_inside c ho hx he hu (hi.mp hu)
        exact same_if (g.walk_edge (mem_union_right _ (mem_sdiff.mpr ⟨h,h₁⟩))) heq
      simp [l,isolated,tag,hu,mt hi.mpr hu]
    obtain ⟨ha,hb⟩ := mem_filter.mp (hs e (mem_filter.mpr ⟨h,h₀⟩))
    have hc := (anchor_iff (g.walk_edge (mem_union_right P ha))).mp hb
    simp [l,isolated,hb,hc]
  have he := g.walk_const hw hc
  simp [l,isolated,ha,tag,hv,hn] at he

end


namespace Plan
variable (q : Plan g P h s b full H A W L Y₀ S α z₀)
include q

omit q₀ in
theorem retained (hc : ActualClock g P F h Y T)
    (p : (q.pack hc).State) (hs : I ⊆ S) :
    ship P (((q.pack hc).frame p).goods I) ⊆ L ∪ W := by
  intro e he
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  obtain ⟨t,ht,hu⟩ := mem_biUnion.mp (mem_toLeft.mp he)
  rcases (q.pack hc).either_task p hs ht with hroot|⟨j,hj,k,rfl⟩
  · exact mem_union_left _ ((mem_union.mp (paid_mem.mp ((q.root hroot).1 hu))).resolve_left hn)
  have hx := (q.option (hs hj) ((q.pack hc).offered p (hs hj) k)).1 hu
  exact mem_union_right _ ((mem_union.mp (inl_mem_disjSum.mp hx)).resolve_left hn)

end Plan
end
end R65.Supply.Pins
