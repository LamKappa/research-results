import RP.SF165.Supply.Folds
import RP.SF165.Supply.Weighted

/-! The original labels stay fixed. Activation introduces one
temporary edge for each silent live row with a positive increment.
Every one of its occurrences has exactly this temporary crossing. -/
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

open R67.Era (word Occ book at_book parent_part owners owner_iff tree tree_sub
  letter weight total timesOf mem_times showing events)
open R67.Era.Season (Scene)
open R65.Supply.Pins (Witnessed)
open R65.Supply.Transport (side)
variable {R₀ : Finset (Era V E)} {h : History E} {Y : ℚ}
    {o o' : Occ V E} {r : Era V E} [q₀ : R67.Era.Season.Precision]
    {c : Scene g P F h Y R₀} {U' : Finset V}
    {s : Mask D → ℚ} {τ : ℚ} {b : ListOf D}

open R67.Era.Season.Scene.Brief (young waiting slack stranded foreign not_late pure_lost)
open R65.Supply.Pins (Relay clients live span gapA silentOn singles doubles)

def offered (c : Scene g P F h Y R₀) (J : Finset V) (R : Finset D)
    (s : Mask D → ℚ) (b : ListOf D) :=
  (clients c J s b).filter fun i => 0 < gapA c R i ∧ silentOn R i

def emit (b : ListOf D) (i : Mask D) := b.packet i center

def cords (c : Scene g P F h Y R₀) (J : Finset V) (R : Finset D)
    (s : Mask D → ℚ) (b : ListOf D) :=
  (offered c J R s b).image (emit b)

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem membership :
    i ∈ offered c J R s b ↔
    (i ∈ young c J ∧ live g P h s b i) ∧ 0 < gapA c R i ∧ silentOn R i := by
  simp only [offered,clients,mem_filter]

structure Run (c : Scene g P F h Y R₀) (J : Finset V) (R : Finset D)
    (s : Mask D → ℚ) (b : ListOf D) (B : Finset (Mask D)) (Z : Finset E) where
  prices : Pins.Books g P h s b
  named : B ⊆ g.labels P h
  small : R.card ≤ 25*c.cap J
  rank : dim (rows id B) ≤ Grades.seats
  reserved : Z ⊆ tree g P F J
  witness : Witnessed g R₀ R Z
  setup : Skeleton g P (tree g P F J \ Z) (cords c J R s b) R B (score g P R₀)

theorem obtain_run (u : Relay c J s b R B L Z) :
    Nonempty (Run c J R s b B Z) := by
  obtain ⟨a⟩ := sparse u.paid u.trimmed (cords c J R s b) (score g P R₀)
  exact ⟨⟨u.books,u.listed,u.small,(Parcel.coord_size u.paid.star.root).trans u.fit,
    u.saved,u.witness,a⟩⟩

namespace Run
variable (a : Run c J R s b B Z)

def fired := (offered c J R s b).filter fun i => Sum.inr (emit b i) ∈ a.setup.test

theorem participants : a.fired ⊆ offered c J R s b := filter_subset ..

include a
theorem activeBit (hi : i ∈ offered c J R s b) : i (emit b i)≠0 :=
  a.prices.law.marks _ (membership.mp hi).1.2.1 center

omit a [QCode E] [QCode V] [QCode D] [DecidableEq D] in
theorem atLabel (hi : i ∈ offered c J R s b) :
    i ∈ g.labels P h := (mem_filter.mp (membership.mp hi).1.1).1

theorem owner (hi : i ∈ offered c J R s b) : g.target P F (emit b i)=J :=
  Era.Docket.alone_here (mem_filter.mp (membership.mp hi).1.1).2.1 (a.activeBit hi)

theorem single (hi : i ∈ offered c J R s b) (hj : j ∈ offered c J R s b)
    (h : i (emit b j) ≠ 0) : i=j :=
  R67.Net.exclusive a.prices.history (atLabel hi) (atLabel hj)
    ((Pricing.preferred a.prices.history (atLabel hi)).mp (membership.mp hi).1.2.2.1)
    ((Pricing.preferred a.prices.history (atLabel hj)).mp (membership.mp hj).1.2.2.1)
    h (a.activeBit hj)

theorem own (hi : i ∈ offered c J R s b) (ho : o ∈ timesOf g R₀ i) :
    Own g P (cords c J R s b) o.2 (emit b i) := by
  obtain ⟨hm,he⟩ := mem_times.mp ho
  have ht := at_book.mp hm
  refine ⟨Era.frozen c.clock ht.1 ht.2,mem_image_of_mem _ hi,
    show letter g o (emit b i)≠0 from he.symm ▸ a.activeBit hi,?_⟩
  intro d hd hh
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
  change letter g o (emit b j)≠0 at hh
  rw [he] at hh
  exact congrArg (emit b) (a.single hi hj hh).symm

omit a [QCode E] [QCode V] [QCode D] [DecidableEq D] in
theorem trueWidth (hi : i ∈ offered c J R s b) (ho : o ∈ timesOf g R₀ i)
    (hw : weight g F o ≤2) : weight g (tree g P F J) o=weight g F o := by
  obtain ⟨hb,hl⟩ := mem_times.mp ho
  have ht := at_book.mp hb
  have he : c.early (letter g o) J := hl.symm ▸ (mem_filter.mp (membership.mp hi).1.1).2
  exact Pins.same_width c ht.1 ht.2 he.1 hw

def idle (o : Occ V E) : ℚ := a.setup.idle (tree g P F J) o.2

def extra (o : Occ V E) : ℚ :=
  if c.cap J < Era.count g P F o.1 J ∧ ¬a.setup.quiet o.2 then 2 else 0

def pay (o : Occ V E) : ℚ := a.idle o + a.extra o

theorem idle_nn (o : Occ V E) : 0 ≤ a.idle o := Nat.cast_nonneg _
theorem extra_nn (o : Occ V E) : 0 ≤ a.extra o := by unfold extra; split <;> norm_num
theorem pay_nn (o : Occ V E) : 0 ≤ a.pay o := add_nonneg (a.idle_nn _) (a.extra_nn _)
theorem pay_idle (o : Occ V E) : a.idle o ≤ a.pay o := le_add_of_nonneg_right (a.extra_nn _)

theorem early (ho : o ∈ book g R₀) (ht : foreign c J (letter g o))
    (hn : ¬a.setup.quiet o.2) : 2 ≤ a.pay o :=
  le_add_of_nonneg_of_le (a.idle_nn _) (ite_eq_left ⟨not_late ho ht,hn⟩).ge

theorem exempt (hi : i ∈ offered c J R s b)
    (ho : o ∈ timesOf g R₀ i) (hn : ¬a.setup.quiet o.2) : 2 ≤ a.pay o := by
  obtain ⟨hb,hl⟩ := mem_times.mp ho
  exact a.early hb (pure_lost (hl.symm ▸ (mem_filter.mp (membership.mp hi).1.1).2)) hn

end Run
end
end R65.Supply.Activation
