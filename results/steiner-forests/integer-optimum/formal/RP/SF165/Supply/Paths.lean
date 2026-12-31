import RP.SF165.Supply.Books
import RP.SF167.ExposurePay

/-! Concrete paths on a minimal completion. The support of the pivots
is their whole original path union, including paths whose coefficient
is zero in a subsequent readout. -/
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

def avoids (g : Net V E D) (R : Finset D) (U : Finset V) :=
  ∀ x ∈ g.important R,x ∉ U

omit [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
     [QCode V] [QCode E] [QCode D] in
omit q₀ in
theorem avoids.silent (h : avoids g R U) : silentOn R (word g U) := by
  intro d hd
  have h₁ := g.important_ends hd
  simp [word,R67.Net.sig,tag,h _ h₁.1,h _ h₁.2]

omit [DecidableEq D] [QCode V] [QCode E] [QCode D] in
theorem roots_in (c : Scene g P F h Y T) (hf : ∀ d ∈ R,g.target P F d=J) :
    support F c.paths R ⊆ tree g P F J := by
  intro e he
  obtain ⟨he,d,hd,hp⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he,(g.owned c.minimal c.routing he hp).symm.trans (hf _ hd)⟩

omit [DecidableEq D] [QCode V] [QCode E] [QCode D] in
theorem join (c : Scene g P F h Y T) (hd : g.target P F d=J) :
    g.walk (P ∪ tree g P F J) (g.ask d).1 (g.ask d).2 := by
  let D₀ := ({d} : Finset D)
  have hs := roots_in c (R:=D₀) (J:=J) fun a ha => (mem_singleton.mp ha).symm ▸ hd
  exact g.lift_walk (R67.Era.connected c.routing (mem_singleton_self d))
    (union_subset_union (Subset.refl P) hs)

omit [DecidableEq D] [QCode V] [QCode E] [QCode D] in
theorem minimal_user (c : Scene g P F h Y T)
    (he : e ∈ F) (hp : c.paths e d≠0) (ha : A ⊆ P ∪ F)
    (hw : g.walk A (g.ask d).1 (g.ask d).2) : e ∈ A := by
  by_contra hn
  obtain ⟨l,hP,hF,hj,_⟩ := g.min_cut c.minimal he
  have hx := g.unique_row c.routing he hP (ne_zero_of_eq_one hj)
    (fun _ hf he => sub_eq_zero.mpr (hF _ (mem_erase.mpr ⟨he,hf⟩)))
  have hh : g.closed A l := by
    intro v hv
    rcases mem_union.mp (ha hv) with h|h
    · exact hP _ h
    exact hF v (mem_erase.mpr ⟨fun h => hn (h ▸ hv),h⟩)
  rw [←hx] at hp
  exact hp (sub_eq_zero.mpr (g.walk_const hw hh))

/- This auxiliary instance has only empty entries. We use the generic
v3 pure-cut lemma, which depends on the original partial routing alone. -/
omit [DecidableEq D] [QCode V] [QCode E] [QCode D] in
def cutRecord (c : Scene g P F h Y T) (d : D) : Era.Docket g P F h Y T where
  clock := c.clock
  history := c.history
  minimal := c.minimal
  paths := c.paths
  routing := c.routing
  roots := fun _ => ∅
  fixed := by simp
  entries := fun _ => ∅
  packet := fun _ _ => d
  mark := by simp
  owner := by simp
  publicRow := by simp
  limitTime := by simp
  localFee := by simp
  single := false
  priority := by simp
  slope := fun _ _ => 0
  limit := by
    intro J U
    exact ⟨le_rfl,by split <;> exact (by first | exact R67.p_pos.le | exact mul_nonneg (by norm_num) R67.p_pos.le)⟩
  budget := by
    intro J i _
    simpa [sumOver] using g.public_nn P h i

omit [DecidableEq D] [QCode V] [QCode E] [QCode D] in
theorem same_width (c : Scene g P F h Y T)
    (hr : r ∈ T) (hu : U ∈ g.active r.old) (ho : owners g P F (word g U)={J})
    (ht : g.width F (tag U)≤2) :
    g.width (tree g P F J) (tag U)=g.width F (tag U) := by
  obtain ⟨d,hd,_⟩ := owner_iff.mp (show J ∈ owners g P F (word g U) from
    by rw [ho]; exact mem_singleton_self _)
  have hs := (cutRecord c d).primary_share hr hu ho ht
  apply congrArg Finset.card
  ext e
  exact ⟨fun h => mem_filter.mpr ⟨tree_sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩,
    fun h => mem_filter.mpr ⟨hs h,(mem_filter.mp h).2⟩⟩

namespace Plan
variable (a : Plan g P h s b full H A W L Y₀ S α z₀)
include a

omit q₀ in
theorem clear (hc : ActualClock g P F h Y T)
    (hi : Inside g R Y₀) (hx : avoids g R U) : (a.pack hc).clear U := by
  intro x h
  rcases mem_union.mp h with h|h <;>
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h <;>
    obtain ⟨p,hp,rfl⟩ := mem_map.mp ht
  · exact hx _ (hi p hp).1
  exact hx _ (hi p hp).2

theorem through (c : Scene g P F h Y T) (ha : A ⊆ F) (hy : R.image g.ask ⊆ Y₀)
    (ht : 0 < g.width (support F c.paths R) (tag U)) : (a.pack c.clock).through U := by
  obtain ⟨e,he⟩ := card_pos.mp ht
  obtain ⟨he,hj⟩ := mem_filter.mp he
  obtain ⟨he,d,hd,hp⟩ := mem_filter.mp he
  let task : Task V D := Sum.inr (g.ask d)
  have hm : task ∈ jobs D Y₀ := mem_map.mpr ⟨_,hy (mem_image_of_mem _ hd),rfl⟩
  let G := strand g P A W L H task
  have hG : G ⊆ add D (P ∪ L) := (a.root hm).1
  have h₁ : G.toLeft ⊆ P ∪ F := fun _ ht =>
    union_subset_union (Subset.refl P) (a.primary.trans ha) (paid_mem.mp (hG (mem_toLeft.mp ht)))
  have h₂ : G ⊆ add D G.toLeft := by
    intro v hv
    cases v with
    | inl e => exact paid_mem.mpr (mem_toLeft.mpr hv)
    | inr e => exact (aux_not_paid (hG hv)).elim
  have h₃ : g.walk G.toLeft (g.ask d).1 (g.ask d).2 :=
    (add_walk g P H).mp ((graph g P H).lift_walk (a.root hm).2.walk h₂)
  have hx : Sum.inl e ∈ G := mem_toLeft.mp (minimal_user c he hp h₁ h₃)
  exact ⟨task,hm,Sum.inl e,mem_filter.mpr ⟨(a.root hm).2.sub hx,hj⟩,hx⟩

end Plan
end
end R65.Supply.Pins
