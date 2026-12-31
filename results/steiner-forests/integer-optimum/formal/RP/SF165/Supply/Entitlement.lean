import RP.SF165.Supply.Policy

/-! Conditions of one public narrow-record quote. These clauses are
proved from the actual measured packet, not from a singleton replacement
chosen with knowledge of the final settled subset. -/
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


variable {a : Batch g P F h Y T s b full H}
namespace Batch
variable (a : Batch g P F h Y T s b full H)


def clear (U : Finset V) := (a.frame a.start).noRoots U
def through (U : Finset V) := (a.frame a.start).busy U
def preferred := ∀ i ∈ a.entries,Pricing.priority g P h i=true

structure Eligible (U : Finset V) : Prop where
  clean : a.clear U
  narrow : g.width a.carrier (tag U) ≤ 2
  rate : a.slope U ≤ Cfg.phys * (g.width a.carrier (tag U):ℚ)
  double : Cfg.phys < a.slope U → a.through U ∨
    (Pricing.priority g P h (word g U)=true ∧ (a.alt (word g U)=true ∨ a.preferred))

include a in
theorem local_age (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (h₁ : (g.ask d).1 ∈ U) (h₂ : (g.ask d).2 ∈ U) :
    g.death P h d ≤ g.lastVisit P h (word g U) := by
  have hw : ¬R67.Era.waits g r d := fun hn => hn (g.same_part (R67.Era.parent_part hu) h₁ h₂)
  rw [R67.Era.wait_test a.clock hr] at hw
  rw [R67.Net.death,R67.Era.use_name a.clock a.history]
  exact (le_of_not_ge hw).trans (R67.Era.late_bound a.clock a.history hr hu)

theorem member_bit (p : a.State) (hi : i ∈ a.entries) (k : Width) : i (a.names p i k) ≠ 0 :=
  a.supported hi (a.offered p hi _)

theorem endpoints (hi : i ∈ a.entries) (hp : Pricing.priority g P h i=true)
    (hd : i d≠0) {e : D} (he : i e≠0) (t u : Bool) :
    (graph g P H).within (explicitEnd g d t) (explicitEnd g e u)
      ((2*Grades.reach)*g.publicTime P h i) := by
  have hx := a.near i (a.eligible hi) d (extra_port hp hd) e (extra_port hp he) t u
  exact (Pins.within H hx).mono (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)) (g.public_nn ..))

theorem local_pair (p : a.State) (hi : i ∈ a.entries) (hp : Pricing.priority g P h i=true)
    (hd : i d≠0) (hx : (a.frame p).admitsSide i x)
    (hz : Transport.side (graph g P H) (.inl d) z) :
    (graph g P H).within x z ((2*Grades.reach)*g.publicTime P h i) := by
  have hm := a.member_bit p hi center
  rcases hx with rfl|rfl <;> rcases hz with rfl|rfl
  · exact a.endpoints hi hp hm hd false false
  · exact a.endpoints hi hp hm hd false true
  · exact a.endpoints hi hp hm hd true false
  · exact a.endpoints hi hp hm hd true true

theorem all_close (p : a.State) (hs : I ⊆ a.entries) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hi : word g U ∈ a.entries) (hp : Pricing.priority g P h (word g U)=true)
    (hc : a.clear U) : (a.frame p).close I U := by
  intro t ht
  rcases a.either_task p hs ht with hroot|⟨j,hj,k,rfl⟩
  · have he := (graph g P H).important_ends hroot
    exact ⟨fun h => (hc _ he.1 h).elim,fun h =>
      (h ((a.frame p).unmarked (Subset.refl _) hc hroot)).elim⟩
  let d := a.names p j k
  have hw := a.offered p (hs hj) k
  have hd := a.member_bit p (hs hj) k
  constructor
  · intro h₁ h₂
    have hz := a.local_age (d:=d) hr hu h₁ h₂
    have hp' := hp
    rw [Pricing.priority,decide_eq_true_eq] at hp'
    have hl : g.publicTime P h j ≤ 2*g.publicTime P h (word g U) :=
      (R67.Net.named_max a.history (a.publicRow (hs hj)) hd).trans
        (mul_le_mul_of_nonneg_left (hz.trans hp'.le) (by norm_num))
    exact (a.first_near (hs hj) hw hw false true).mono
      ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg Grades.reach)).trans_eq (by ring))
  intro h x hx z _ hz
  exact a.local_pair p hi hp h hx hz

theorem order_width (hr : r ∈ T) (hu : U ∈ g.active r.old) (hi : word g U ∈ a.entries) :
    (graph g P H).width (material P a.carrier H) (tag U) = g.width a.carrier (tag U) :=
  width (frozen a.clock hr hu) (a.quietRows _ hi) _

theorem used_one (p : a.State) (I : Finset (Mask D)) (U : Finset V)
    (h₀ : 0 < (a.frame p).residual I U)
    (ht : a.slope U ≤ Cfg.phys*((graph g P H).width (material P a.carrier H) (tag U):ℚ)) :
    ∃ e ∈ (graph g P H).crossingSet (material P a.carrier H) (tag U),
      e ∈ (a.frame p).goods I := by
  by_contra! hn
  have he : (a.frame p).unused I U = (graph g P H).width (material P a.carrier H) (tag U) := by
    apply congrArg Finset.card
    ext e
    simp only [R67.Net.crossingSet,mem_filter,mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hn e (mem_filter.mpr h)⟩,h.2⟩⟩
  have hv := (lt_max_iff.mp h₀).resolve_left (lt_irrefl _)
  rw [he] at hv
  exact (sub_pos.mp hv).not_ge ht

/-- The one-used-exit case needs the concrete replacement that was
already present in an earlier selected packet. -/
theorem touches (p : a.State) (hs : I ⊆ a.entries)
    (hmatch : a.Consistent p I) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hi : word g U ∈ a.entries) (hn : word g U ∉ I)
    (h₀ : 0 < (a.frame p).residual I U) (ht : a.Eligible U) (k : Width) :
    ∃ e ∈ (graph g P H).crossingSet (a.route (Sum.inl (a.names p (word g U) k))) (tag U),
      e ∈ (a.frame p).goods I := by
  let K := graph g P H
  let M := material P a.carrier H
  let i := word g U
  let m := a.frame p
  let d := a.names p i k
  have hw : K.width M (tag U) ≤ 2 := (a.order_width hr hu hi).trans_le ht.narrow
  have hrate : a.slope U ≤ Cfg.phys*(K.width M (tag U):ℚ) := by
    rw [show K.width M (tag U)=_ from a.order_width hr hu hi];exact ht.rate
  have hd := a.active _ hi _ (a.offered p hi k)
  have hm : K.sig (tag U) (Sum.inl d) ≠ 0 := a.member_bit p hi k
  obtain ⟨e,he,hEe⟩ := hd.cross hm
  refine ⟨e,mem_filter.mpr ⟨hEe,(mem_filter.mp he).2⟩,?_⟩
  by_contra hem
  have hu₁ : 1 ≤ m.unused I U := by
    exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp he).1,hem⟩,
      (mem_filter.mp he).2⟩⟩
  have hhigh : Cfg.phys < a.slope U := by
    have hx := (lt_max_iff.mp h₀).resolve_left (lt_irrefl _)
    exact (le_mul_of_one_le_right phys_pos.le (Nat.one_le_cast.mpr hu₁)).trans_lt (sub_pos.mp hx)
  have heven (t) (hsel : t ∈ m.wordsAt I) (f : Material E D)
      (hf : f ∈ K.crossingSet M (tag U)) (hf' : f ∈ a.route t) :
      K.sig (tag U) t ≠ 0 := by
    intro hz
    apply hem
    apply mem_biUnion.mpr
    refine ⟨t,hsel,?_⟩
    by_cases hfe : f=e
    · exact hfe ▸ hf'
    exact (m.selected hsel).even_other hw hz hf he hfe hf'
  rcases ht.double hhigh with hroot|⟨hpri,hcase⟩
  · obtain ⟨t,hh,f,hf,hf'⟩ := hroot
    exact heven t (a.basis_held p I hh) f hf hf'
      (m.unmarked (Subset.refl _) ht.clean hh)
  obtain ⟨f,hf,hf'⟩ := a.used_one p I U h₀ hrate
  obtain ⟨t,ht',hp⟩ := mem_biUnion.mp hf'
  have hnz := heven t ht' _ hf hp
  rcases a.either_task p hs ht' with hroot|⟨j,hj,l,rfl⟩
  · exact hnz (m.unmarked (Subset.refl _) ht.clean hroot)
  have hb : i (a.names p j l) ≠ 0 := hnz
  rcases hcase with halt|hall
  · have hm : p.val i ∈ a.locked p I :=
      hmatch _ hi hn halt ⟨_,Pouch.enters.mpr ⟨j,hj,l,rfl⟩,hb⟩
    have hd' : d ∈ a.locked p I := by
      unfold d i; rw [a.expanded p hi halt]; exact hm
    exact hem (mem_biUnion.mpr ⟨_,(a.inl_word p hs).mpr hd',hEe⟩)
  have hE := R67.Net.exclusive a.history (a.publicRow hi) (a.publicRow (hs hj))
    ((Pricing.preferred a.history (a.publicRow hi)).mp hpri)
    ((Pricing.preferred a.history (a.publicRow (hs hj))).mp (hall j (hs hj))) hb
    (a.member_bit p (hs hj) _)
  exact hn (hE.symm ▸ hj)

theorem permitted (p : a.State) (hs : I ⊆ a.entries)
    (hmatch : a.Consistent p I) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hi : word g U ∈ a.entries) (hn : word g U ∉ I)
    (h₀ : 0 < (a.frame p).residual I U) (ht : a.Eligible U) :
    (a.frame p).Pertains I U := by
  refine ⟨hi,hn,a.quietRows _ hi,(a.order_width hr hu hi).trans_le ht.narrow,
    ht.clean,?_,fun k => a.member_bit p hi k,
    fun k => a.touches p hs hmatch hr hu hi hn h₀ ht k,?_⟩
  · rw [a.order_width hr hu hi]
    exact ht.rate
  intro hh
  rcases ht.double (hh.trans_le ((a.frame p).residual_bound ..).2) with h|h
  · exact .inl h
  exact .inr (a.all_close p hs hr hu hi h.1 ht.clean)

theorem loan (p : a.State) (hs : I ⊆ a.entries)
    (hmatch : a.Consistent p I) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hi : word g U ∈ a.entries) (hn : word g U ∉ I)
    (ht : a.Eligible U) :
    a.slope U ≤ Cfg.phys*((a.frame p).unused I U:ℚ) + (a.frame p).claimCost I r U := by
  rw [add_comm,←sub_le_iff_le_add]
  by_cases hx : 0 < (a.frame p).residual I U
  · rw [Frame.claimCost,ite_eq_left (a.permitted p hs hmatch hr hu hi hn hx ht)]
    exact le_max_right ..
  exact ((le_max_right ..).trans (le_of_not_gt hx)).trans ((a.frame p).claim_bound ..).1

end Batch
end
end R65.Supply.Pins
