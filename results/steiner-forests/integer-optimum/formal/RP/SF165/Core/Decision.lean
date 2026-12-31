import RP.SF165.Core.Recursion
import RP.SF165.Core.Target

namespace R65
open R67 Finset
open scoped Classical
noncomputable section

def policy (g : Net V E D) [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
    (es : List E) {M : ℕ} (q : Finset E → Offer E M) : R67.Program E :=
  ⟨g.ordinaryOut es,fun p => ⟨(q p).stop,(bins M)^3,(q p).take,fun _ => unitCost M,
     fun _ => unit_nn M⟩⟩

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
    (g : Net V E D) {M : ℕ} (es : List E) (q : Finset E → Offer E M)

def answer (P : Finset E) (j : ℕ) := (policy g es q).run g j P

theorem unfold_step (P : Finset E) (j : ℕ) :
    answer g es q P (j+1) = g.cheapestOf (q P).stop (List.ofFn fun t : R65.Slot M =>
      (q P).take t ∪ answer g es q (P ∪ (q P).take t) j) := by
  rw [answer,R67.Program.run]
  rfl

theorem all_levels (hm : 0 < M) (hall : ∀ e, e ∈ es) (hg : g.possible)
    (hq : ∀ P : Finset E, g.free ⊆ P → (q P).Good g P)
    (P : Finset E) (hp : g.free ⊆ P) (j : ℕ) :
    g.completes P (answer g es q P j) ∧
      g.bill (answer g es q P j) ≤ (Cfg.r + R65.slack M j) * g.opt P := by
  induction j generalizing P with
  | zero =>
    change g.completes P (g.ordinaryOut es P) ∧ g.bill (g.ordinaryOut es P) ≤ _
    have ub := g.ordinaryUpper hg es hall P
    obtain ⟨F,hf,ht⟩ := g.optimal_minimal hg P
    have hy := (g.vol_cover (g.ordinary_spec hg es hall P) g.nn
      (g.covers_true hf.serves)).trans_eq ((g.value_true F).trans ht)
    rw [initial_slack]
    exact ⟨ub.1.serves,ub.2.trans (mul_le_mul_of_nonneg_left hy (by norm_num))⟩
  | succ j ih =>
    have H (t : R65.Slot M) := ih (P ∪ (q P).take t) (hp.trans subset_union_left)
    have good := hq P hp
    constructor
    · rw [unfold_step]
      have z := (g.cheapestOf_spec (q P).stop (List.ofFn fun t : R65.Slot M =>
        (q P).take t ∪ answer g es q (P ∪ (q P).take t) j)).1
      rcases List.mem_cons.mp z with h|h
      · rw [h];exact good.1
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
      rw [← hi]
      exact g.completes_add (H i).1
    · apply Offer.upper _ _ _ good hm j
      · exact (policy g es q).le_stop g j P
      intro i
      exact ((policy g es q).le_child g j P i).trans (add_le_add_right (H i).2 _)

def solve := g.finish es (answer g es q g.free (R65.depth M))

theorem finish (hm : 0 < M) (hall : ∀ e,e ∈ es)
    (hq : g.possible → ∀ P : Finset E, g.free ⊆ P → (q P).Good g P) :
    g.returned (solve g es q) (16563/10000) := by
  apply g.finish_spec es hall
  intro hg
  have ho := all_levels g es q hm hall hg (hq hg) g.free (Subset.refl _) (R65.depth M)
  rw [end_slack hm,add_zero] at ho
  exact ho

theorem restore {n : ℕ} (a : Input.Instance n) (out : Option (Finset a.ID))
    {c : ℚ} (h : a.core.returned out c) : a.graph.returned out c := by
  cases out with
  | none =>
    intro he
    exact h (a.core.possible_iff.mp (a.same_possible.mpr (a.graph.possible_iff.mpr he)))
  | some A =>
    rw [Net.returned] at h ⊢
    rw [a.same_opt] at h
    exact ⟨(a.same_serves A).mp h.1,(a.same_forest A).mp h.2.1,h.2.2⟩
end
end R65
