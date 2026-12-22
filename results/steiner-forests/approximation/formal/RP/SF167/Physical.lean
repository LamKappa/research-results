import RP.SF167.Codec
import RP.SF167.Constants
import Research.Graph
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Tauto

/-! Finite physical multigraph semantics. Names in D may repeat their endpoints.
Two distinct IDs with the same endpoints remain distinct purchases. -/
namespace R67
abbrev Bit := ZMod 2


structure Census (V E D : Type) where
  vertices : Fintype V
  idV : DecidableEq V
  names : Fintype D
  codeV : QCode V
  codeE : QCode E

def Census.reset {V E D T : Type} (b : Census V E D) (order : QCode T) : Census V T D :=
  ⟨b.vertices,b.idV,b.names,b.codeV,order⟩

structure Net (V E D : Type) where
  data : Census V E D
  ends : E → V × V
  ask : D → V × V
  cost : E → ℚ
  nn : ∀ e, 0 ≤ cost e

namespace Net
open Finset
variable {V E D : Type} [DecidableEq E] (g : Net V E D)
def graph : Research.PhysicalGraph V E := ⟨g.ends⟩
def paid (P : Finset E) : E → Bool := fun e => decide (e ∈ P)
def walk (P : Finset E) : V → V → Prop := g.graph.Reach (paid P)
def serves (P : Finset E) : Prop := ∀ d, g.walk P (g.ask d).1 (g.ask d).2
def forest (P : Finset E) : Prop :=
  ∀ e ∈ P, ¬ g.walk (P.erase e) (g.ends e).1 (g.ends e).2
def closed (P : Finset E) (l : V → Bit) : Prop :=
  ∀ e ∈ P, l (g.ends e).1 = l (g.ends e).2
def sig (l : V → Bit) (d : D) : Bit := l (g.ask d).1 - l (g.ask d).2
def jump (l : V → Bit) (e : E) : Bit := l (g.ends e).1 - l (g.ends e).2
def bill (P : Finset E) : ℚ := ∑ e ∈ P, g.cost e

variable {P A B F : Finset E} {x y : V}
theorem walk_const (h : g.walk P x y) {l : V → Bit} (hl : g.closed P l) :
    l x = l y := by
  unfold walk at h
  induction h with
  | refl => rfl
  | @snoc a b _ step ih =>
    apply ih.trans
    obtain ⟨e,he,heq⟩ := step
    have eq := hl e (by simpa [paid] using he)
    change g.ends e = (a,b) ∨ g.ends e = (b,a) at heq
    rcases heq with h|h
    · simpa [h] using eq
    · simpa [h] using eq.symm

theorem walk_iff_cut :
    g.walk P x y ↔ ∀ l : V → Bit, g.closed P l → l x = l y := by
  constructor
  · exact fun h _ h' => g.walk_const h h'
  · classical
    intro h
    let l := fun v => if g.walk P x v then (1 : Bit) else 0
    have hl : g.closed P l := by
      intro e he
      have step : g.graph.Adj (paid P) (g.ends e).1 (g.ends e).2 :=
        ⟨e, by simp [paid,he], Or.inl rfl⟩
      have eq : g.walk P x (g.ends e).1 ↔ g.walk P x (g.ends e).2 :=
        ⟨fun w => Research.PhysicalGraph.Reach.snoc w step,
         fun w => Research.PhysicalGraph.Reach.snoc w (g.graph.adj_symm step)⟩
      simp only [l,eq]
    have hxy := h l hl
    have hx : g.walk P x x := .refl
    by_contra hn
    simp [l,hx,hn] at hxy

theorem serves_iff :
    g.serves P ↔ ∀ l : V → Bit, g.closed P l → g.sig l = 0 := by
  constructor
  · intro h l hl
    funext d
    exact sub_eq_zero.mpr (g.walk_const (h d) hl)
  · intro h d
    apply g.walk_iff_cut.mpr
    intro l hl
    exact sub_eq_zero.mp (congrFun (h l hl) d)

theorem lift_walk (h : g.walk A x y) (hab : A ⊆ B) : g.walk B x y :=
  g.walk_iff_cut.mpr fun _ hl => g.walk_const h (fun e he => hl e (hab he))

theorem lift_serves (h : g.serves A) (hab : A ⊆ B) : g.serves B :=
  fun d => g.lift_walk (h d) hab

theorem closed_union {l : V → Bit} :
    g.closed (A ∪ B) l ↔ g.closed A l ∧ g.closed B l := by
  constructor
  · exact fun h => ⟨fun e he => h e (mem_union_left _ he),fun e he => h e (mem_union_right _ he)⟩
  · rintro ⟨ha,hb⟩ e he
    exact (mem_union.mp he).elim (ha e) (hb e)

theorem erase_cycle (h : g.serves P) {e : E}
    (hw : g.walk (P.erase e) (g.ends e).1 (g.ends e).2) :
    g.serves (P.erase e) := by
  apply g.serves_iff.mpr
  intro l hl
  apply g.serves_iff.mp h l
  intro i hi
  by_cases he : i = e
  · subst i
    exact g.walk_const hw hl
  · exact hl i (mem_erase.mpr ⟨he, hi⟩)

theorem minimal_forest (h : g.serves P) (hmin : ∀ e ∈ P, ¬ g.serves (P.erase e)) :
    g.forest P := fun e he hw => hmin e he (g.erase_cycle h hw)

theorem shrink (h : g.serves P) : ∃ H ⊆ P, g.serves H ∧ g.forest H := by
  classical
  let S := P.powerset.filter g.serves
  have hn : S.Nonempty := ⟨P, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl P),h⟩⟩
  obtain ⟨H,hH,hl⟩ := S.exists_min_image card hn
  have hh := mem_filter.mp hH
  have sub := mem_powerset.mp hh.1
  refine ⟨H,sub,hh.2,g.minimal_forest hh.2 ?_⟩
  intro e he hdel
  have hm : H.erase e ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset e H).trans sub),hdel⟩
  exact (not_lt_of_ge (hl _ hm)) (card_lt_card (erase_ssubset he))

omit [DecidableEq E] in
theorem bill_nn (A : Finset E) : 0 ≤ g.bill A :=
  sum_nonneg fun e _ => g.nn e

omit [DecidableEq E] in
@[simp] theorem bill_empty : g.bill ∅ = 0 := by simp [bill]

omit [DecidableEq E] in
theorem bill_mono (hab : A ⊆ B) : g.bill A ≤ g.bill B :=
  sum_le_sum_of_subset_of_nonneg hab fun i _ _ => g.nn i

theorem bill_union (A B : Finset E) :
    g.bill (A ∪ B) + g.bill (A ∩ B) = g.bill A + g.bill B :=
  sum_union_inter

theorem union_le (A B : Finset E) : g.bill (A ∪ B) ≤ g.bill A + g.bill B := by
  linarith [g.bill_union A B, g.bill_nn (A ∩ B)]

theorem disjoint_bill {A B : Finset E} (dis : Disjoint A B) :
    g.bill (A ∪ B) = g.bill A + g.bill B := by
  simpa [Finset.disjoint_iff_inter_eq_empty.mp dis] using g.bill_union A B

theorem bill_diff (hab : A ⊆ B) : g.bill (B \ A) + g.bill A = g.bill B := sum_sdiff hab

def completes (P A : Finset E) : Prop := g.serves (P ∪ A)

theorem completes_add (h : g.completes (P ∪ A) B) : g.completes P (A ∪ B) := by
  simpa [completes, union_assoc] using h

theorem completes_monotone (h : g.completes P F) (A : Finset E) :
    g.completes (P ∪ A) F :=
  g.lift_serves h (union_subset_union (subset_union_left) (Subset.refl F))

theorem completes_trim (h : g.completes P F) : g.completes P (F \ P) := by
  unfold completes
  have eq : P ∪ (F \ P) = P ∪ F := by ext i; simp
  rw [eq]
  exact h

variable [Fintype E]

def possible : Prop := g.serves univ
theorem possible_iff : g.possible ↔ ∃ A, g.serves A :=
  ⟨fun h => ⟨univ,h⟩,fun ⟨_,h⟩ => g.lift_serves h (subset_univ _)⟩

def cheapest (P A : Finset E) : Prop :=
  g.completes P A ∧ ∀ B, g.completes P B → g.bill A ≤ g.bill B

theorem has_cheapest (hg : g.possible) (P : Finset E) :
    ∃ A, g.cheapest P A ∧ Disjoint P A := by
  classical
  let S := (univ : Finset E).powerset.filter (g.completes P)
  have hf : g.completes P univ := g.lift_serves hg subset_union_right
  have hn : S.Nonempty :=
    ⟨univ,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hf⟩⟩
  obtain ⟨A,hA,hl⟩ := S.exists_min_image g.bill hn
  have h1 := (mem_filter.mp hA).2
  refine ⟨A \ P, ⟨g.completes_trim h1,?_⟩, ?_⟩
  · intro B hB
    exact (g.bill_mono sdiff_subset).trans (hl B
      (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hB⟩))
  · exact disjoint_left.mpr fun e he he' => (mem_sdiff.mp he').2 he

end Net
end R67
