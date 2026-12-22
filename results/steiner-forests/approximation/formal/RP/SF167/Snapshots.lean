import RP.SF167.Signal
import Mathlib.Algebra.Order.Archimedean.Real.Basic
/-! Last-step projection. Only one linear inequality on the mean exposed
weight is needed for the cost argument. No pricing oracle is asserted. -/
namespace R67.Net
open Finset
noncomputable section
variable {V E D Ω Ξ : Type} [DecidableEq E] [DecidableEq D]
  [Fintype D] [Fintype Ω] [Fintype Ξ] (g : Net V E D)

/-- A first collection indexed by Ω and per-direction pairs of supports indexed by Ξ.
This is finite data, potentially exponential, for a feasible physical instance. -/
structure Snapshots (Ω Ξ : Type) [Fintype Ω] [Fintype Ξ] where
  oldLaw : Mass Ω
  oldMask : Ω → Mask D
  old : Ω → Finset E
  oldOK : ∀ i, g.realizes ∅ (old i) (oldMask i)
  oldFair : ∀ f : Mask D → ℚ, oldLaw.avg (fun i => f (oldMask i)) = (fair D).avg f
  law : Mask D → Mass Ξ
  prevMask : Mask D → Ξ → Mask D
  prev : Mask D → Ξ → Finset E
  add : Mask D → Ξ → Finset E
  prevOK : ∀ b i, g.realizes ∅ (prev b i) (prevMask b i)
  nextOK : ∀ b i, g.realizes ∅ (add b i) b
  prevFair : ∀ b (f : Mask D → ℚ), (law b).avg (fun i => f (prevMask b i)) = (fair D).avg f

variable [Fintype E] [DecidableEq V] [Fintype V]

namespace Snapshots
variable {g} (s : g.Snapshots Ω Ξ)
def first := s.oldLaw.avg (fun i => g.bill (s.old i))
def extra := (fair D).avg fun b => (s.law b).avg fun i => g.bill (s.add b i \ s.prev b i)
def price := max (2*s.first) (4*s.extra)

/-- The original agreement on the distribution of (mask, physical partition).
Written as equality against all tests constant on a partition class. -/
def consistent : Prop :=
  ∀ b (f : Mask D → Finset E → ℚ),
    (∀ a P Q, g.partitionEq P Q → f a P = f a Q) →
    s.oldLaw.avg (fun i => f (s.oldMask i) (s.old i)) =
    (s.law b).avg (fun i => f (s.prevMask b i) (s.prev b i))

def calibrated (es : List E) : Prop :=
  (fair D).avg (fun b => s.oldLaw.avg (fun i => g.exposed es b (s.old i))) ≤
  (fair D).avg (fun b => (s.law b).avg (fun i => g.exposed es b (s.prev b i)))

theorem sufficient (hs : s.consistent) (es : List E) : s.calibrated es := by
  apply Mass.mono
  intro b
  exact (hs b (fun _ P => g.exposed es b P) (fun _ _ _ h => g.exposed_same h es b)).le

theorem residual {es : List E} (hs : s.calibrated es) (hg : g.possible)
    (hall : ∀ e, e ∈ es) :
    s.oldLaw.avg (fun i => g.ordinaryY es (s.old i)) ≤ 2*s.extra := by
  have hz : (fair D).avg (fun b => s.oldLaw.avg (fun i => g.exposed es b (s.old i))) ≤
      s.extra := by
    refine hs.trans ?_
    apply Mass.mono
    intro b
    apply Mass.mono
    intro i
    exact g.exposed_le hg es hall (s.nextOK b i) _
  rw [Mass.swap (fair D) s.oldLaw (fun b i => g.exposed es b (s.old i))] at hz
  have he : ∀ i, (fair D).avg (fun b => g.exposed es b (s.old i)) =
      (1/2)*g.ordinaryY es (s.old i) := by
    intro i
    rw [one_div,inv_mul_eq_div]
    exact g.signal_half _ _
  simp only [he] at hz
  rw [Mass.scale] at hz
  linarith

def output (es : List E) (i : Ω) :=
  g.prune es (s.old i ∪ g.ordinaryOut es (s.old i))

theorem delivered (hg : g.possible) (es : List E) (hall : ∀ e, e ∈ es) (i : Ω) :
    g.serves (s.output es i) ∧ g.forest (s.output es i) ∧
    g.bill (s.output es i) ≤ g.bill (s.old i) + 2*g.ordinaryY es (s.old i) := by
  obtain ⟨h1,h2⟩ := g.ordinaryUpper hg es hall (s.old i)
  obtain ⟨hp,hf,hb⟩ := g.prune_all es _ h1.serves (fun e _ => hall e)
  exact ⟨hp,hf,hb.trans ((g.union_le _ _).trans (add_le_add_right h2 _))⟩

theorem rounding {es : List E} (hs : s.calibrated es) (hg : g.possible)
    (hall : ∀ e, e ∈ es) :
    s.oldLaw.avg (fun i => g.bill (s.output es i)) ≤ 3/2*s.price := by
  have h := s.oldLaw.mono fun i => (s.delivered hg es hall i).2.2
  rw [Mass.add,Mass.scale] at h
  have h1 : 2*s.first ≤ s.price := le_max_left _ _
  have h2 : 4*s.extra ≤ s.price := le_max_right _ _
  unfold first at h1
  linarith only [h,h1,h2,s.residual hs hg hall]

theorem best {es : List E} (hs : s.calibrated es) (hg : g.possible)
    (hall : ∀ e, e ∈ es) :
    ∃ i, 0 < s.oldLaw.w i ∧ g.serves (s.output es i) ∧ g.forest (s.output es i) ∧
      g.bill (s.output es i) ≤ 3/2*s.price := by
  obtain ⟨i,hi,hb⟩ := s.oldLaw.pick (fun i => g.bill (s.output es i))
  obtain ⟨hf,ht,_⟩ := s.delivered hg es hall i
  exact ⟨i,hi,hf,ht,hb.trans (s.rounding hs hg hall)⟩

theorem gap {es : List E} (hs : s.calibrated es) (hg : g.possible)
    (hall : ∀ e, e ∈ es) : g.opt ∅ ≤ 3/2*s.price := by
  obtain ⟨_,_,hf,_,hb⟩ := s.best hs hg hall
  exact (g.opt_le (P:=∅) (F:=_) (by simpa [completes] using hf)).trans hb

end Snapshots


omit [Fintype E] [DecidableEq V] [Fintype V] in
theorem snapshot_lift {F : Finset E} (h : g.Minimal ∅ F) :
    ∃ t : g.Snapshots (Mask D) (Mask D), t.consistent ∧ t.price = g.bill F := by
  obtain ⟨s,hr⟩ := g.routes_of_completion h.serves
  have hn : ∀ i ∈ F, s i ≠ 0 := fun _ hi => g.min_used h hr hi
  let t : g.Snapshots (Mask D) (Mask D) :=
    { oldLaw := fair D
      oldMask := id
      old := support F s
      oldOK := fun i => g.support_join hr i
      oldFair := fun _ => rfl
      law := fun _ => fair D
      prevMask := fun _ => id
      prev := fun _ => support F s
      add := fun b _ => support F s b
      prevOK := fun _ i => g.support_join hr i
      nextOK := fun b _ => g.support_join hr b
      prevFair := fun _ _ => rfl }
  have he : t.first = (1/2)*g.bill F := g.half_cost hn
  have hd : t.extra = (1/4)*g.bill F := by
    change (fair D).avg (fun b => (fair D).avg (fun a =>
      g.bill (support F s b \ support F s a))) = _
    rw [Mass.swap (fair D) (fair D) (fun b a => g.bill (support F s b \ support F s a))]
    exact g.mean_union hn
  refine ⟨t,fun _ _ _ => rfl,?_⟩
  rw [Snapshots.price,he,hd]
  apply le_antisymm
  · apply max_le <;> linarith
  · exact le_trans (by linarith : g.bill F ≤ 2*(1/2*g.bill F)) (le_max_left _ _)

omit [DecidableEq V] [Fintype V] in
theorem lift_opt (hg : g.possible) :
    ∃ t : g.Snapshots (Mask D) (Mask D), t.consistent ∧ t.price = g.opt ∅ := by
  obtain ⟨F,hf,_,he⟩ := g.opt_cert hg ∅
  obtain ⟨R,hsub,hm⟩ := g.residual_minimal hf.1
  obtain ⟨t,hc,hp⟩ := g.snapshot_lift hm
  exact ⟨t,hc,hp.trans (le_antisymm ((g.bill_mono hsub).trans_eq he) (g.opt_le hm.serves))⟩

/-- All finite mixtures of legal first supports and pairs of supports.
Allowing an arbitrary index permits multiple occurrences of the same action. -/
def rates (es : List E) : Set ℚ :=
  {v | ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (s : g.Snapshots A B),
    s.calibrated es ∧ s.price = v}

end
end R67.Net
