import RP.SF165.Supply.Trace

/-! A physical comparison with arbitrary service IDs and an independent
ordinary history. Permitted records are charged only after all their
geometric and original-name conditions hold. -/
namespace R65.Supply.Transport
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize prec prec_pos prec_eq ε p p_pos
open R67.Era (word sumOver sums nonnegative_sum)
open R67.Net (tag)
open scoped Classical
variable {V E D E₀ D₀ : Type} [DecidableEq V] [Fintype V]
    [DecidableEq E] [DecidableEq E₀] [DecidableEq D] [Fintype D₀]
    {o : Net V E₀ D₀} {T : Finset (Era V E₀)}
    {g : Net V E D} {F H : Finset E} {y : Mask D₀ → ℚ}
    {i j : Mask D₀} {I I' c : Finset (Mask D₀)}
    {U S : Finset V} {x v z : V} {e e₁ e₂ : E} {d : D} {r : Era V E₀}

structure Frame (o : Net V E₀ D₀) (T : Finset (Era V E₀)) (g : Net V E D)
    (F : Finset E) (y : Mask D₀ → ℚ) where
  roots : Finset D
  entries : Finset (Mask D₀)
  packet : Mask D₀ → Pouch D
  route : D → Finset E
  primary : ∀ d ∈ roots,Trace g F d (route d)
  optional : ∀ i ∈ entries,∀ k,Trace g F (packet i k) (route (packet i k))
  localFee : ∀ i ∈ entries,∀ j k : Net.Arm,
    g.within (g.endsAt packet (i,j)) (g.endsAt packet (i,k)) (Grades.reach*y i)
  nn : ∀ i, 0 ≤ y i
  positive : ∀ i ∈ entries,0 < y i
  fund : (∑ i ∈ entries,y i) ≤ g.bill F
  horizon : ∀ t : ℚ,0 ≤ t → (∑ r ∈ T with r.finish ≤ t,r.len) ≤ t
  duration : ∀ r ∈ T,∀ U ∈ o.active r.old,word o U ∈ entries →
    r.finish ≤ Grades.inv*y (word o U)
  enabled : Finset V → Prop
  slope : Finset V → ℚ
  nonnegative : ∀ U,0 ≤ slope U
  budget : ∀ i ∈ entries,
    sumOver o T (fun _ U => if word o U=i then slope U else 0) ≤ y i
  physical : ∀ e ∈ F,
    sumOver o T (fun _ U => if enabled U then g.cap (tag U) e else 0) ≤ g.cost e

namespace Frame
variable (a : Frame o T g F y)


def representative (i : Mask D₀) := a.packet i center
def road (i : Mask D₀) := a.route (a.representative i)
def admitsSide (i : Mask D₀) (x : V) := side g (a.representative i) x
def wordsAt (I : Finset (Mask D₀)) := a.roots ∪ Pouch.collected a.packet (I ∩ a.entries)
def goods (I : Finset (Mask D₀)) := (a.wordsAt I).biUnion a.route
def noRoots (U : Finset V) := ∀ x ∈ g.important a.roots,x ∉ U
def busy (U : Finset V) := ∃ d ∈ a.roots,∃ e ∈ g.crossingSet F (tag U),e ∈ a.route d

def close (I : Finset (Mask D₀)) (U : Finset V) :=
  ∀ d ∈ a.wordsAt I,
    ((g.ask d).1 ∈ U → (g.ask d).2 ∈ U →
       g.within (g.ask d).1 (g.ask d).2 ((2*Grades.reach)*y (word o U))) ∧
    (word g U d ≠ 0 → ∀ x, a.admitsSide (word o U) x → ∀ z ∈ U,side g d z →
       g.within x z ((2*Grades.reach)*y (word o U)))

def unused (I : Finset (Mask D₀)) (U : Finset V) :=
  g.width (F \ a.goods I) (tag U)
def residual (I : Finset (Mask D₀)) (U : Finset V) :=
  max 0 (a.slope U - Cfg.phys*(a.unused I U:ℚ))

/-- A receipt is valid at the initial allocation only when every
potential endpoint has a route back via an already used crossing. -/
structure Pertains (I : Finset (Mask D₀)) (U : Finset V) : Prop where
  row : word o U ∈ a.entries
  fresh : word o U ∉ I
  enabled : a.enabled U
  narrow : g.width F (tag U) ≤ 2
  clear : a.noRoots U
  rate : a.slope U ≤ Cfg.phys*(g.width F (tag U):ℚ)
  separates : ∀ k,word g U (a.packet (word o U) k)≠0
  used : ∀ k,∃ e ∈ g.crossingSet (a.route (a.packet (word o U) k)) (tag U),e ∈ a.goods I
  double : Cfg.phys < a.residual I U → a.busy U ∨ a.close I U

def labelEdges (I : Finset (Mask D₀)) (U : Finset V) :=
  if Cfg.phys < a.residual I U then g.crossingSet F (tag U)
  else g.crossingSet (a.road (word o U)) (tag U)
def claimCost (I : Finset (Mask D₀)) (_ : Era V E₀) (U : Finset V) :=
  if a.Pertains I U then a.residual I U else 0
def piece (I : Finset (Mask D₀)) (r : Era V E₀) (U : Finset V) (e : E) :=
  if e ∈ a.labelEdges I U then a.claimCost I r U / (a.labelEdges I U).card else 0
def receipt (I : Finset (Mask D₀)) (e : E) :=
  sumOver o T (fun r U => a.piece I r U e)
def source (I : Finset (Mask D₀)) (i : Mask D₀) :=
  sumOver o T (fun r U => if word o U=i then a.claimCost I r U else 0)
def worth (I : Finset (Mask D₀)) (V₁ : Finset (Mask D₀)) :=
  sumOver o T (fun r U => if word o U ∈ V₁ then a.claimCost I r U else 0)

theorem selected (hd : d ∈ a.wordsAt I) : Trace g F d (a.route d) := by
  rcases mem_union.mp hd with h|h
  · exact a.primary _ h
  obtain ⟨i,hi,k,rfl⟩ := Pouch.enters.mp h
  exact a.optional _ (mem_inter.mp hi).2 _

theorem sub (I) : a.goods I ⊆ F :=
  biUnion_subset.mpr fun _ hd => (a.selected hd).sub

theorem grow (hs : I ⊆ I') : a.goods I ⊆ a.goods I' :=
  biUnion_subset_biUnion_of_subset_left _ (union_subset_union (Subset.refl _)
    (Pouch.collected_mono (inter_subset_inter hs (Subset.refl _))))

theorem served (hs : I ⊆ a.entries) :
    g.onNames (a.roots ∪ Pouch.collected a.packet I) (a.goods I) := by
  intro d hd
  have hd' : d ∈ a.wordsAt I := by rwa [wordsAt,inter_eq_left.mpr hs]
  exact g.lift_walk (a.selected hd').walk (subset_biUnion_of_mem a.route hd')

omit [DecidableEq D] in
theorem unmarked (hs : S ⊆ U) (hn : a.noRoots U) (hd : d ∈ a.roots) :
    word g S d=0 := by
  obtain ⟨hx,hy⟩ := g.important_ends hd
  exact sub_eq_zero.mpr (R67.Net.tagged.mpr (iff_of_false
    (fun h => hn _ hx (hs h)) (fun h => hn _ hy (hs h))))

theorem residual_bound (I U) :
    0 ≤ a.residual I U ∧ a.residual I U ≤ a.slope U :=
  ⟨le_max_left ..,max_le (a.nonnegative U) (sub_le_self _
    (mul_nonneg phys_pos.le (Nat.cast_nonneg _)))⟩

theorem claim_bound (I r U) :
    0 ≤ a.claimCost I r U ∧ a.claimCost I r U ≤ a.slope U := by
  unfold claimCost
  split
  · exact a.residual_bound ..
  exact ⟨le_rfl,a.nonnegative _⟩

theorem or_zero (I r U) : a.Pertains I U ∨ a.claimCost I r U=0 := by
  by_cases h : a.Pertains I U
  · exact .inl h
  exact .inr (ite_eq_right h)

theorem road_once (ht : a.Pertains I U) : g.width (a.road (word o U)) (tag U) = 1 :=
  (a.optional _ ht.row center).narrow ht.narrow (ht.separates center)

theorem high (ht : a.Pertains I U) (hh : Cfg.phys < a.residual I U) :
    g.width F (tag U)=2 ∧ g.crossingSet F (tag U) ⊆ a.goods I := by
  have h₁ := (lt_max_iff.mp hh).resolve_left phys_pos.not_gt
  have h₂ := ht.rate
  have hn := ht.narrow
  have h₃ : (1:ℚ)+(a.unused I U:ℚ)<(g.width F (tag U):ℚ) := by
    unfold Cfg.phys at h₁ h₂
    linarith only [h₁,h₂]
  have h₄ : 1+a.unused I U < g.width F (tag U) := by exact_mod_cast h₃
  refine ⟨by omega,?_⟩
  have hz : (g.crossingSet (F \ a.goods I) (tag U)) = ∅ :=
    card_eq_zero.mp (show a.unused I U=0 from by omega)
  intro e he
  by_contra hh
  exact notMem_empty e (hz ▸ (show e ∈ g.crossingSet (F \ a.goods I) (tag U) from
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp he).1,hh⟩,(mem_filter.mp he).2⟩))

theorem label_sub (ht : a.Pertains I U) :
    a.labelEdges I U ⊆ g.crossingSet F (tag U) := by
  unfold labelEdges
  split
  · exact Subset.refl _
  exact filter_subset_filter _ (a.optional _ ht.row center).sub

theorem cash_cross (ht : a.Pertains I U) : a.labelEdges I U ⊆ a.goods I := by
  unfold labelEdges
  split
  next hh => exact (a.high ht hh).2
  obtain ⟨e,he,hg⟩ := ht.used center
  intro f hf
  exact (card_le_one.mp (a.road_once ht).le _ he _ hf) ▸ hg

theorem enough (ht : a.Pertains I U) :
    1 ≤ (a.labelEdges I U).card ∧ a.claimCost I r U ≤ (a.labelEdges I U).card * Cfg.phys := by
  rw [claimCost,ite_eq_left ht,labelEdges]
  split
  next hh =>
    exact ⟨show 1≤g.width F (tag U) from by rw [(a.high ht hh).1];decide,
      (a.residual_bound ..).2.trans (ht.rate.trans_eq (mul_comm ..))⟩
  next hn =>
    rw [show (g.crossingSet (a.road (word o U)) (tag U)).card=1 from a.road_once ht,
      Nat.cast_one,one_mul]
    exact ⟨le_rfl,le_of_not_gt hn⟩


end Frame
end
end R65.Supply.Transport
