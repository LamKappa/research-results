import RP.SF165.Supply.Kruskal
import RP.SF165.Supply.Stars
import RP.SF165.Supply.Paths

/-! In each ordinary block, the earlier inserted real edges have
both endpoints on the same side. The only possible earlier crossing
at an activated occurrence is its one fixed temporary name. -/
namespace R65.Supply.Activation
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Net (tag)
open scoped Classical

open R65.Supply.Pins (Task Material material graph ship add Identifies)
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E]
    [DecidableEq D] [Fintype D] [QCode V] [QCode D] [QCode E]
    {g : Net V E D} {P F A W Z L : Finset E} {B : Finset (Mask D)}
    {R H : Finset D} {X J U : Finset V} {T K C K₀ : Finset (Material E D)}
    {e f : Material E D} {d : D} {x y : V} {m l : V → Bit} {z z' i j : Mask D}

open R67.Era (word Occ book at_book parent_part)
variable {R₀ : Finset (Era V E)} {h : History E} {Y : ℚ} {o p : Occ V E}
    {j₀ j₁ : E}

def rooms (g : Net V E D) (R₀ : Finset (Era V E)) (e : E) :=
  (book g R₀).filter fun o => (g.ends e).1 ∈ o.2 ∧ (g.ends e).2 ∈ o.2

def depth (g : Net V E D) (R₀ : Finset (Era V E)) (e : E) :=
  if h : (rooms g R₀ e).Nonempty then
    ((exists_min_image (rooms g R₀ e) (fun o => o.2.card) h).choose).2.card
  else Fintype.card V+1

def score (g : Net V E D) (P : Finset E) (R₀ : Finset (Era V E)) :
    Material E D → ℕ :=
  Sum.elim (fun e => if e ∈ P then 0 else depth g R₀ e+2) (fun _ => 1)

structure Own (g : Net V E D) (P : Finset E) (H : Finset D)
    (U : Finset V) (d : D) : Prop where
  base : g.closed P (tag U)
  eligible : d ∈ H
  separates : word g U d≠0
  only : ∀ f ∈ H,word g U f≠0 → f=d

section
omit [QCode V] [QCode E] [QCode D] [DecidableEq D] [Fintype D]

theorem fits (ho : o ∈ book g R₀) (hx : (g.ends j₀).1 ∈ o.2) (hy : (g.ends j₀).2 ∈ o.2) :
    depth g R₀ j₀ ≤ o.2.card := by
  have h₀ : o ∈ rooms g R₀ j₀ := mem_filter.mpr ⟨ho,hx,hy⟩
  have h : (rooms g R₀ j₀).Nonempty := ⟨_,h₀⟩
  rw [depth,dite_eq_left h]
  exact (exists_min_image _ (fun o => o.2.card) h).choose_spec.2 _ h₀

theorem earlier (he : depth g R₀ j₀ ≤ U.card) :
    ∃ p ∈ rooms g R₀ j₀,p.2.card ≤ U.card := by
  unfold depth at he
  split at he
  next h => exact ⟨_,(exists_min_image _ (fun o => o.2.card) h).choose_spec.1,he⟩
  exact (Nat.not_succ_le_self _ (he.trans (card_le_univ _))).elim

theorem sidewise (hc : ActualClock g P F h Y R₀)
    (ho : o ∈ book g R₀) (hc' : p ∈ book g R₀)
    (hi : p.2.card ≤ o.2.card) (hx : x ∈ p.2) (hy : y ∈ p.2) :
    tag o.2 x=tag o.2 y := by
  have hs (a) (hp : a ∈ p.2) (hh : a ∈ o.2) : p.2 ⊆ o.2 := by
    obtain ⟨hr,hu⟩ := at_book.mp ho
    obtain ⟨hq,hv⟩ := at_book.mp hc'
    rcases le_total p.1.finish o.1.finish with h₀|h₀
    · exact Era.inside_block (hc.nested hq hr h₀).1 (parent_part hv) (parent_part hu) hp hh
    exact (eq_of_subset_of_card_le
      (Era.inside_block (hc.nested hr hq h₀).1 (parent_part hu) (parent_part hv) hh hp) hi).symm.le
  exact R67.Net.tagged.mpr ⟨fun h => hs _ hx h hy,fun h => hs _ hy h hx⟩

theorem early_closed (hc : ActualClock g P F h Y R₀)
    (ho : o ∈ book g R₀) (he : score g P R₀ (Sum.inl j₀) ≤ o.2.card+2) :
    g.jump (tag o.2) j₀=0 := by
  apply sub_eq_zero.mpr
  by_cases h : j₀ ∈ P
  · exact Era.frozen hc (at_book.mp ho).1 (at_book.mp ho).2 _ h
  simp only [score,Sum.elim_inl,ite_eq_right h,Nat.add_le_add_iff_right] at he
  obtain ⟨p,hp,hl⟩ := earlier he
  obtain ⟨hp,hx,hy⟩ := mem_filter.mp hp
  exact sidewise hc ho hp hl hx hy

end

namespace Own
variable (u : Own g P H U d)
include u

theorem edge : (graph g P H).jump (tag U) (Sum.inr d)≠0 := by
  simpa only [word,R67.Net.sig,R67.Net.jump,graph,Sum.elim_inr,ite_eq_left u.eligible] using u.separates

theorem exclusive (he : e ∈ material P W H)
    (hj : (graph g P H).jump (tag U) e≠0) :
    e=Sum.inr d ∨ ∃ i ∈ W,e=Sum.inl i ∧ g.jump (tag U) i≠0 := by
  rcases e with j|a
  · have ha : j ∉ P := fun h => hj (sub_eq_zero.mpr (u.base j h))
    exact .inr ⟨_,(mem_union.mp (inl_mem_disjSum.mp he)).resolve_left ha,rfl,hj⟩
  have hh := inr_mem_disjSum.mp he
  exact .inl (congrArg Sum.inr (u.only a hh (by
    simpa only [word,R67.Net.sig,R67.Net.jump,graph,Sum.elim_inr,ite_eq_left hh] using hj)))

theorem included (hk : Ordered (graph g P H) (material P W H) (score g P R₀) K) :
    Sum.inr d ∈ K := by
  apply hk.first (inr_mem_disjSum.mpr u.eligible) u.edge
  intro f hf hw hj
  rcases u.exclusive hf hj with h|⟨i,_,rfl,_⟩
  · exact h
  have hi : i ∉ P := fun h => hj (sub_eq_zero.mpr (u.base _ h))
  simp [score,hi] at hw

end Own

theorem internal_link (hc : ActualClock g P F h Y R₀) (ho : o ∈ book g R₀)
    (u : Own g P H o.2 d)
    (hk : Ordered (graph g P H) (material P W H) (score g P R₀) K)
    (hj : j₀ ∈ P ∪ W) (hx : (g.ends j₀).1 ∈ o.2) (hy : (g.ends j₀).2 ∈ o.2) :
    (graph g P H).walk (K.erase (Sum.inr d)) (g.ends j₀).1 (g.ends j₀).2 := by
  have hl : score g P R₀ (Sum.inl j₀) ≤ o.2.card+2 := by
    simp only [score,Sum.elim_inl]
    split
    · exact Nat.zero_le _
    exact Nat.add_le_add_right (fits ho hx hy) _
  apply hk.inside (inl_mem_disjSum.mpr hj) (R67.Net.tagged.mpr (iff_of_true hx hy)) u.edge
  intro f hf h₀ h₁
  rcases u.exclusive hf h₁ with ht|⟨e,_,rfl,hj⟩
  · exact ht
  exact (hj (early_closed hc ho (h₀.trans hl))).elim

end
end R65.Supply.Activation
