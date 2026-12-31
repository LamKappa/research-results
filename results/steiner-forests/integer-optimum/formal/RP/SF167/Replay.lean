import RP.SF167.Growth
/-! Replay a previously constructed history after buying any extra material.
Only edges actually needed at readback will be billed. -/
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] (g : Net V E D)
variable {P B H : Finset E} {e : E}

def restore (B : Finset E) (e : E) (H : Finset E) : Finset E :=
  if g.completes B H then H else insert e H

def replay : History E → Finset E → Finset E
  | .done,_ => ∅
  | .tick e _ tail, B => g.restore B e (replay tail (insert e B))

theorem disjoint_minimal (h : g.Minimal B H) : Disjoint B H := by
  apply disjoint_left.mpr
  intro i hi hh
  obtain ⟨l,hp,_,hj,_⟩ := g.min_cut h hh
  simp [jump,hp i hi] at hj

theorem restored (h : g.Minimal (insert e B) H) : g.Minimal B (g.restore B e H) := by
  unfold restore
  have hn : e ∉ H := fun he => disjoint_left.mp (g.disjoint_minimal h) (mem_insert_self _ _) he
  split
  next hf =>
    refine ⟨hf,?_⟩
    intro i hi hdel
    apply h.necessary i hi
    exact g.lift_serves hdel (union_subset_union (subset_insert _ _) (Subset.refl _))
  next hf =>
    constructor
    · have eq : B ∪ insert e H = insert e B ∪ H := by ext i; simp
      rw [completes,eq]
      exact h.serves
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · rwa [erase_insert hn]
      · intro hh
        apply h.necessary _ hi
        apply g.lift_serves hh
        intro j hj
        rcases mem_union.mp hj with hb|hj
        · exact mem_union_left _ (mem_insert_of_mem hb)
        obtain ⟨h1,h2⟩ := mem_erase.mp hj
        rcases mem_insert.mp h2 with rfl|h2
        · exact mem_union_left _ (mem_insert_self _ _)
        · exact mem_union_right _ (mem_erase.mpr ⟨h1,h2⟩)

theorem free_restore (cost : E → ℚ) (hz : cost e = 0) :
    ∑ i ∈ g.restore B e H, cost i = ∑ i ∈ H, cost i := by
  unfold restore
  split
  · rfl
  · by_cases he : e ∈ H
    · rw [insert_eq_of_mem he]
    · rw [sum_insert he,hz,zero_add]

variable [DecidableEq V] [Fintype V]

def replayTime : History E → Finset E → Finset E → ℚ
  | .done,_,_ => 0
  | .tick e t tail,P,B =>
    t * ((g.awake P B).card : ℚ) + replayTime tail (insert e P) (insert e B)

def volume : History E → Finset E → ℚ
  | .done,_ => 0
  | .tick e t tail,P => t * ((g.active P).card : ℚ) + volume tail (insert e P)

theorem replay_self (h : History E) (P : Finset E) :
    g.replayTime h P P = g.volume h P := by
  induction h generalizing P with
  | done => rfl
  | tick e t tail ih => rw [replayTime,volume,awake_self,ih]

theorem bill_split (P H : Finset E) (w : E → ℚ) (t : ℚ) :
    ∑ i ∈ H, w i = ∑ i ∈ H, g.updated P w t i + t * ∑ i ∈ H, g.load P i := by
  simp only [updated,sum_sub_distrib,mul_sum,sub_add_cancel]

theorem replay_result {w : E → ℚ} {h : History E} (hist : g.Progress P w h)
    (hpb : P ⊆ B) :
    g.Minimal B (g.replay h B) ∧
    ∑ i ∈ g.replay h B, w i ≤ 2*g.replayTime h P B := by
  induction hist generalizing B with
  | done complete =>
    rw [replay,replayTime]
    exact ⟨g.minimal_empty (g.lift_serves complete hpb),by simp⟩
  | @tick P w e t tail _ _ ht he _ _ ih =>
    obtain ⟨hmin,hb⟩ := ih (B:=insert e B) (insert_subset_insert _ hpb)
    have hnew := g.restored hmin
    have hd := g.degree_bound hpb hnew
    rw [replay,replayTime]
    refine ⟨hnew,?_⟩
    have hz : g.updated P w t e = 0 := sub_eq_zero.mpr he
    rw [g.bill_split P _ w t,g.free_restore _ hz]
    linarith only [hb,mul_le_mul_of_nonneg_left hd ht]

variable [Fintype E]
def ordinaryOut (es : List E) (P : Finset E) := g.replay (g.ordinary es P) P
def ordinaryY (es : List E) (P : Finset E) := g.volume (g.ordinary es P) P

theorem ordinaryUpper (hg : g.possible) (es : List E) (hall : ∀ e, e ∈ es) (P : Finset E) :
    g.Minimal P (g.ordinaryOut es P) ∧ g.bill (g.ordinaryOut es P) ≤ 2*g.ordinaryY es P := by
  simpa only [replay_self,bill,ordinaryOut,ordinaryY] using g.replay_result (g.ordinary_spec hg es hall P) (Subset.refl P)

/-- Once-only pricing on real edge IDs, without assuming the trial is a forest. -/
theorem replay_after (hg : g.possible) (es : List E) (hall : ∀ e, e ∈ es)
    (P Q : Finset E) :
    let h := g.ordinary es P
    let S := Q ∪ g.replay h (P ∪ Q)
    g.completes P S ∧ g.bill S ≤ g.bill Q + 2*g.replayTime h P (P ∪ Q) := by
  obtain ⟨hm,hc⟩ := g.replay_result (g.ordinary_spec hg es hall P)
    (subset_union_left (s₂:=Q))
  exact ⟨g.completes_add hm.serves,(g.union_le _ _).trans (add_le_add_right hc _)⟩

end
end R67.Net
