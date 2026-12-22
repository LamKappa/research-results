import RP.SF167.Degree
/-! Ordinary synchronous growth. At each step process any existing tight
external edge first, then move to the first tight edge with positive load.
Stop when every named demand lies within a physical block. -/
namespace R67
noncomputable section
open Finset
open scoped Classical

def firstMin {I : Type} (value : I → ℚ) : List I → Option I
  | [] => none
  | x::xs =>
    match firstMin value xs with
    | none => some x
    | some y => if value x ≤ value y then some x else some y

theorem firstMin_spec {I : Type} (val : I → ℚ) (l : List I) :
    (firstMin val l = none ∧ l = []) ∨
    ∃ i, firstMin val l = some i ∧ i ∈ l ∧ ∀ j ∈ l, val i ≤ val j := by
  induction l with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons x xs ih =>
    right
    rcases ih with ⟨_,rfl⟩ | ⟨y,hy,hm,hmin⟩
    · exact ⟨x,rfl,by simp,by simp⟩
    rw [firstMin,hy]
    by_cases hxy : val x ≤ val y
    · simp only [ite_eq_left hxy]
      refine ⟨x,rfl,by simp,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact le_rfl
      · exact hxy.trans (hmin j hj)
    · simp only [ite_eq_right hxy]
      refine ⟨y,rfl,List.mem_cons.mpr (.inr hm),?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact le_of_not_ge hxy
      · exact hmin j hj

inductive History (E : Type)
  | done
  | tick (edge : E) (time : ℚ) (tail : History E)

namespace Net
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V] (g : Net V E D)

def eligible (P : Finset E) (w : E → ℚ) (e : E) : Prop :=
  ¬g.walk P (g.ends e).1 (g.ends e).2 ∧ (w e = 0 ∨ 0 < g.load P e)

instance eligibleDec (P : Finset E) (w : E → ℚ) (e : E) :
    Decidable (g.eligible P w e) := by unfold eligible;infer_instance

def timeTo (P : Finset E) (w : E → ℚ) (e : E) : ℚ :=
  w e / g.load P e

def updated (P : Finset E) (w : E → ℚ) (t : ℚ) (i : E) := w i - t*g.load P i

def candidates (es : List E) (P : Finset E) (w : E → ℚ) : List E :=
  es.filter fun e => decide (g.eligible P w e)

theorem mem_candidates (es : List E) (P : Finset E) (w : E → ℚ) (e : E) :
    e ∈ g.candidates es P w ↔ e ∈ es ∧ g.eligible P w e := by
  simp [candidates]

def chooseEdge (es : List E) (P : Finset E) (w : E → ℚ) :=
  firstMin (g.timeTo P w) (g.candidates es P w)

def growth (es : List E) : ℕ → Finset E → (E → ℚ) → History E
  | 0,_,_ => .done
  | fuel+1,P,w =>
    if g.serves P then .done else
    match g.chooseEdge es P w with
    | none => .done
    | some e =>
      let t := g.timeTo P w e
      .tick e t (growth es fuel (insert e P) (g.updated P w t))

inductive Progress : Finset E → (E → ℚ) → History E → Prop
  | done {P w} (complete : g.serves P) : Progress P w .done
  | tick {P w e t h}
      (still : ¬ g.serves P)
      (fresh : ¬g.walk P (g.ends e).1 (g.ends e).2)
      (nn : 0 ≤ t)
      (tight : w e = t*g.load P e)
      (safe : ∀ i, 0 ≤ g.updated P w t i)
      (tail : Progress (insert e P) (g.updated P w t) h) :
      Progress P w (.tick e t h)

variable {P : Finset E} {w : E → ℚ}

theorem zero_load {i : E} (h : g.walk P (g.ends i).1 (g.ends i).2) :
    g.load P i = 0 := by
  apply sum_eq_zero
  intro S hS
  simp [cap,jump,g.walk_const h (g.active_closed hS)]

theorem next_price {es : List E} (hall : ∀ e, e ∈ es)
    (hw : ∀ i, 0 ≤ w i) (he : e ∈ g.candidates es P w)
    (hme : ∀ i ∈ g.candidates es P w, g.timeTo P w e ≤ g.timeTo P w i) :
    ¬g.walk P (g.ends e).1 (g.ends e).2 ∧ 0 ≤ g.timeTo P w e ∧
    w e = g.timeTo P w e * g.load P e ∧ ∀ i, 0 ≤ g.updated P w (g.timeTo P w e) i := by
  obtain ⟨_,hn,hact⟩ := (g.mem_candidates _ _ _ _).mp he
  refine ⟨hn,div_nonneg (hw _) (g.load_nn _ _),?_,?_⟩
  · unfold timeTo
    rcases hact with hz | hp
    · simp [hz]
    · exact (div_mul_cancel₀ _ hp.ne').symm
  · intro i
    unfold updated
    by_cases hi : 0 < g.load P i
    · have hf : ¬ g.walk P (g.ends i).1 (g.ends i).2 := fun h => hi.ne' (g.zero_load h)
      have hd := hme i ((g.mem_candidates _ _ _ _).mpr ⟨hall i,hf,Or.inr hi⟩)
      exact sub_nonneg.mpr ((le_div_iff₀ hi).mp hd)
    · have he0 := le_antisymm (le_of_not_gt hi) (g.load_nn P i)
      simpa [he0] using hw i


variable [Fintype E]

theorem nonempty_step (hg : g.possible) (hn : ¬g.serves P) (w : E → ℚ) :
    ∃ i, g.eligible P w i := by
  have hne := mt g.idle_iff.mp hn
  obtain ⟨S,hs⟩ := nonempty_iff_ne_empty.mpr hne
  have hcut := g.active_need hs
  have hall : ¬ g.closed univ (tag S) := fun h => hcut (g.serves_iff.mp hg _ h)
  unfold closed at hall
  push Not at hall
  obtain ⟨e,_,hjump⟩ := hall
  have hl : 0 < g.load P e := by
    apply sum_pos' (fun i _ => g.cap_nn _ _)
    exact ⟨S,hs,by simp [cap,jump,sub_eq_zero,hjump]⟩
  exact ⟨e,fun h => hl.ne' (g.zero_load h),.inr hl⟩

theorem choice_spec (hg : g.possible) {es : List E} (hall : ∀ e, e ∈ es)
    (hn : ¬g.serves P) (hw : ∀ i, 0 ≤ w i) :
    ∃ e, g.chooseEdge es P w = some e ∧
    ¬g.walk P (g.ends e).1 (g.ends e).2 ∧ 0 ≤ g.timeTo P w e ∧
    w e = g.timeTo P w e * g.load P e ∧ ∀ i, 0 ≤ g.updated P w (g.timeTo P w e) i := by
  rcases firstMin_spec (g.timeTo P w) (g.candidates es P w) with ⟨_,he⟩|⟨e,he,hm,hmin⟩
  · obtain ⟨i,hi⟩ := g.nonempty_step hg hn w
    have hm := (g.mem_candidates es P w i).mpr ⟨hall i,hi⟩
    rw [he] at hm
    contradiction
  · exact ⟨e,he,g.next_price hall hw hm hmin⟩

theorem progress (hg : g.possible) {es : List E} (hall : ∀ e, e ∈ es)
    (n : ℕ) (hw : ∀ i, 0 ≤ w i) (hn : Fintype.card E ≤ n + P.card) :
    g.Progress P w (g.growth es n P w) := by
  induction n generalizing P w with
  | zero =>
    rw [growth]
    apply Progress.done
    by_contra h
    obtain ⟨i,_,he,_⟩ := g.choice_spec hg hall h hw
    have hi : i ∉ P := fun hm => he (g.walk_edge hm)
    have hc := card_le_univ (insert i P)
    rw [card_insert_of_notMem hi] at hc
    omega
  | succ n ih =>
    rw [growth]
    split
    next h => exact .done h
    next h =>
      obtain ⟨e,he,fresh,hnn,hpr,hs⟩ := g.choice_spec hg hall h hw
      rw [he]
      have hnp : e ∉ P := fun hm => fresh (g.walk_edge hm)
      exact .tick h fresh hnn hpr hs (ih hs (by rw [card_insert_of_notMem hnp]; omega))

def ordinary (es : List E) (P : Finset E) :=
  g.growth es (Fintype.card E) P g.cost

theorem ordinary_spec (hg : g.possible) (es : List E) (hall : ∀ e, e ∈ es)
    (P : Finset E) : g.Progress P g.cost (g.ordinary es P) :=
  g.progress hg hall _ g.nn (by omega)

end Net
end
end R67
