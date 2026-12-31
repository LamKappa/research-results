import RP.SF165.Supply.RowSupport
import RP.SF165.Supply.Anchor
import RP.SF165.Supply.Periods

/-! A fixed inaccessible endpoint supplies one idle crossing, and
supplies two when its row is a double. This also holds on an
exceptional block with the precharged endpoint allowance. -/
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
open R67.Era.Season.Scene.Brief (young waiting slack stranded foreign not_late pure_lost)

variable {a : Batch g P F h Y T s b full H}

variable {Z : Finset E}

def pinned (g : Net V E D) (P F : Finset E) (J : Finset V) (R : Finset D)
    (Z : Finset E) := anchor g P (tree g P F J \ Z) (g.important R)

def availableAt (g : Net V E D) (P F : Finset E) (J : Finset V) (R : Finset D)
    (Z : Finset E) := accessible g P (tree g P F J \ Z) (g.important R)

def bothFree (g : Net V E D) (P F : Finset E) (J : Finset V) (R : Finset D)
    (Z : Finset E) (d : D) :=
  ¬pinned g P F J R Z (g.ask d).1 ∧ ¬pinned g P F J R Z (g.ask d).2

def unpegged (g : Net V E D) (P F : Finset E) (J : Finset V) (R : Finset D)
    (Z : Finset E) (d : D) (x : V) :=
  Transport.side g d x ∧ ¬pinned g P F J R Z x

omit q₀ [QCode V] [QCode E] [QCode D] [Fintype D] [DecidableEq D] in
theorem missing_end (hm : ¬availableAt g P F J R Z d) :
    ∃ x,unpegged g P F J R Z d x := by
  by_cases h : pinned g P F J R Z (g.ask d).1
  · exact ⟨_,Or.inr rfl,fun he => hm ⟨h,he⟩⟩
  exact ⟨_,Or.inl rfl,h⟩

structure Confined (c : Scene g P F h Y T) (J : Finset V) (R : Finset D) (Z : Finset E)
    (a : Batch g P F h Y T s b full H) (p : a.State) (I : Finset (Mask D)) : Prop
    extends Credit c J R a p I where
  prior : full=false
  witness : Witnessed g T R Z
  stay : a.realUse p I ⊆ carried g P (tree g P F J \ Z) (g.important R)

namespace Confined
variable {p : a.State} (u : Confined c J R Z a p I)
include u

theorem forced_edge (ho : o ∈ book g T) (he : c.early (letter g o) J)
    (hd : letter g o d≠0) (hx : unpegged g P F J R Z d x)
    (hx' : x ∈ o.2) (hr : avoids g R o.2) : 1 ≤ a.idle p I o.2 := by
  have htarget := Era.Docket.alone_here he.1 hd
  have hj := join c htarget
  have aux (z : V) (hz : z ∉ o.2) (hw : g.walk (P ∪ tree g P F J) x z) :
      1 ≤ a.idle p I o.2 := by
    obtain ⟨e,h₀,h₁⟩ := leftover c u.witness ho hr hx' hx.2 hw hz
    exact a.idle_one p I (u.owner.symm ▸ h₀) (fun h => h₁ (u.stay h))
  rcases hx.1 with h|h
  · exact aux _ (fun hz => hd (sub_eq_zero.mpr (R67.Net.tagged.mpr
      ⟨fun _ => hz,fun _ => h ▸ hx'⟩))) (h.symm ▸ hj)
  exact aux _ (fun hz => hd (sub_eq_zero.mpr (R67.Net.tagged.mpr
    ⟨fun _ => h ▸ hx',fun _ => hz⟩))) (h.symm ▸ g.walk_symm hj)

theorem other_names (hi : i ∈ g.labels P h) (hq : Pricing.priority g P h i=true)
    (hn : i ∉ I) : ∀ j ∈ I,∀ k, i (a.names p j k)=0 := by
  intro j hj k
  by_contra hh
  have hp := u.preference u.prior j (u.sub hj)
  have h₁ := R67.Net.exclusive c.history hi (a.publicRow (u.sub hj))
    ((Pricing.preferred c.history hi).mp hq)
    ((Pricing.preferred c.history (a.publicRow (u.sub hj))).mp hp)
    hh (a.member_bit p (u.sub hj) _)
  exact hn (h₁.symm ▸ hj)

theorem at_endpoint (ho : o ∈ book g T) (he : c.early (letter g o) J)
    (hq : Pricing.priority g P h (letter g o)=true) (hn : letter g o ∉ I)
    (hd : letter g o d≠0) (hx : unpegged g P F J R Z d x) (hx' : x ∈ o.2) :
    1+doubles g F o ≤ u.value o := by
  by_cases hc : avoids g R o.2 ∧ avoids g H o.2
  · have h₁ := u.forced_edge ho he hd hx hx' hc.1
    unfold doubles
    split
    next hw =>
      obtain ⟨hr,hu⟩ := at_book.mp ho
      have heq : g.width a.carrier (tag o.2)=2 := u.owner.symm ▸
        ((same_width c hr hu he.1 hw.le).trans hw)
      have hs := u.other_names (Era.listed c.clock ho) hq hn
      have hidle := a.entirely_idle p u.sub (u.free _ hc.1) hc.2.silent
        (frozen c.clock hr hu) heq.le hs h₁
      exact (by rw [hidle,heq];norm_num : (1:ℚ)+1≤a.idle p I o.2).trans (u.idle o)
    exact (by rw [add_zero]; exact Nat.one_le_cast.mpr h₁ :
      (1:ℚ)+0≤a.idle p I o.2).trans (u.idle o)
  have ht := u.limit ho (pure_lost he) hc
  unfold doubles
  split <;> linarith only [ht]

theorem off_value (ho : o ∈ book g T) (he : c.early (letter g o) J)
    (hq : Pricing.priority g P h (letter g o)=true) (hn : letter g o ∉ I)
    (hd : letter g o d≠0) (hx : unpegged g P F J R Z d x) :
    1+doubles g F o ≤ u.value o + 2*away x o := by
  by_cases h : x ∈ o.2
  · rw [away,ite_eq_right (not_not.mpr h),mul_zero,add_zero]
    exact u.at_endpoint ho he hq hn hd hx h
  rw [away,ite_eq_left h]
  unfold doubles
  split <;> linarith only [u.value_nn o]

theorem both_value (ho : o ∈ book g T) (he : c.early (letter g o) J)
    (hq : Pricing.priority g P h (letter g o)=true) (hn : letter g o ∉ I)
    (hd : letter g o d≠0) (hx : bothFree g P F J R Z d) :
    1+doubles g F o ≤ u.value o := by
  obtain ⟨x,hx',ha⟩ := Transport.inside hd
  have hn' : ¬pinned g P F J R Z x := by
    rcases ha with rfl|rfl
    · exact hx.1
    exact hx.2
  exact u.at_endpoint ho he hq hn hd ⟨ha,hn'⟩ hx'

theorem reserved (hz : Z ⊆ tree g P F J) (o : Occ V E) :
    weight g Z o ≤ a.idle p I o.2 := by
  apply R67.Net.width_mono
  intro e he
  refine mem_sdiff.mpr ⟨u.owner.symm ▸ hz he,fun h => ?_⟩
  exact (mem_sdiff.mp (carried_into (u.stay h))).2 he

end Confined
end
end R65.Supply.Pins
