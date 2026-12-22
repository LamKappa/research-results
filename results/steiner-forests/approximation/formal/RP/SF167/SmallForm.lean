import RP.SF167.NodeGrid

namespace R67.Matrix
open Finset

variable {X Y I : Type} {d : ℕ} {B C : ℚ} {f h : Form X} {rows : Rows X}

structure Small (d : ℕ) (B : ℚ) (f : Form X) : Prop where
  base : Narrow d B f.base
  terms : ∀ t ∈ f.terms, Narrow d B t.2

namespace Small

theorem widen (hf : Small d B f) (hc : B ≤ C) : Small d C f :=
  ⟨hf.base.increase hc,fun _ ht => (hf.terms _ ht).increase hc⟩

theorem embed (hf : Small d B f) (e : ℕ) : Small (d*e) B f :=
  ⟨hf.base.embed _,fun _ ht => (hf.terms _ ht).embed _⟩

theorem cst {r : ℚ} (hr : Narrow d B r) : Small d B (Form.constant (X:=X) r) :=
  ⟨hr,by simp [Form.constant]⟩

theorem var (i : X) (hb : 1 ≤ B) : Small d B (Form.var i) := by
  refine ⟨Narrow.zero d (zero_le_one.trans hb),?_⟩
  intro t ht
  have he : t=(i,1) := List.mem_singleton.mp ht
  rw [he]
  exact Narrow.one _ hb

theorem summands [QCode I] (S : Finset I) (i : I → X) {r : I → ℚ}
    (hb : 0 ≤ B) (hr : ∀ j, Narrow d B (r j)) : Small d B (Form.sum S i r) := by
  refine ⟨Narrow.zero d hb,?_⟩
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  exact hr j

theorem plus (hf : Small d B f) (hh : Small d C h) : Small d (B+C) (f.plus h) := by
  refine ⟨hf.base.add hh.base,?_⟩
  intro t ht
  rcases List.mem_append.mp ht with ha|ha
  · exact (hf.terms _ ha).increase (le_add_of_nonneg_right
      ((abs_nonneg _).trans hh.base.norm))
  exact (hh.terms _ ha).increase (le_add_of_nonneg_left ((abs_nonneg _).trans hf.base.norm))

theorem shift (hf : Small d B f) {r : ℚ} (hr : Narrow d C r) :
    Small d (B+C) (f.shift r) :=
  ⟨hf.base.add hr,fun _ ht =>
    (hf.terms _ ht).increase (le_add_of_nonneg_right ((abs_nonneg _).trans hr.norm))⟩

theorem times (hf : Small d B f) {r : ℚ} {e : ℕ} (hr : Narrow e 2 r) :
    Small (d*e) (2*B) (Form.times r f) := by
  refine ⟨hf.base.scale hr,?_⟩
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact (hf.terms _ hu).scale hr

theorem rename (hf : Small d B f) (τ : X → Y) : Small d B (f.rename τ) := by
  refine ⟨hf.base,?_⟩
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact hf.terms _ hu

end Small

def SlimRows (d : ℕ) (B : ℚ) (r : Rows X) :=
  ∀ l ∈ r, Small d B l.left ∧ Small d B l.right

namespace SlimRows

theorem nil : SlimRows d B ([] : Rows X) := by simp [SlimRows]
theorem cons {l : Line X} (h1 : Small d B l.left) (h2 : Small d B l.right)
    (hh : SlimRows d B rows) : SlimRows d B (l::rows) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|hr
  · exact ⟨h1,h2⟩
  exact hh _ hr

theorem append {l r : Rows X} (hl : SlimRows d B l) (hr : SlimRows d B r) :
    SlimRows d B (l++r) :=
  fun _ ht => (List.mem_append.mp ht).elim (hl _) (hr _)

theorem block [QCode I] {A : Finset I} {G : I → Rows X}
    (hh : ∀ i, SlimRows d B (G i)) : SlimRows d B (each A G) := by
  intro t ht
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
  exact hh i _ hi

theorem rename (hh : SlimRows d B rows) (τ : X → Y) :
    SlimRows d B (renamed τ rows) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact ⟨(hh _ hu).1.rename _,(hh _ hu).2.rename _⟩

end SlimRows
end R67.Matrix
