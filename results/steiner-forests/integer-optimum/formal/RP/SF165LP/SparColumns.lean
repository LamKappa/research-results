import RP.SF165LP.SparSystem

/-! Although variable names have arbitrarily many possible child prefixes,
every assignment may be restricted to the finite set of printed columns.
All input coordinates survive, including coordinates with zero cost. -/
namespace R65.Journal.Spar
noncomputable section
open R67 R67.Matrix Finset
open scoped Classical

variable {E D : Type} (p : R67.Matrix.Problem E D)

theorem columns_determine (x y : Key E D → ℝ) (h : ∀ k ∈ columns p, x k = y k) :
    (RealHolds p.rows x ↔ RealHolds p.rows y) ∧ p.minimize.real x = p.minimize.real y := by
  have hf (f : Form (Key E D)) (hsub : f.terms ⊆ terms p) :
      f.real x = f.real y := by
    have he : (f.terms.map fun t => (t.2:ℝ) * x t.1) =
        (f.terms.map fun t => (t.2:ℝ) * y t.1) := by
      apply List.map_congr_left
      intro t ht
      exact congrArg ((t.2:ℝ) * ·) (h t.1
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hsub ht,rfl⟩)))
    rw [Form.real,Form.real,he]
  have hl (r) (hr : r ∈ p.rows) :
      r.left.real x ≤ r.right.real x ↔ r.left.real y ≤ r.right.real y := by
    have hi : r.left.terms ++ r.right.terms ⊆ terms p := by
      intro t ht
      exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨r,hr,ht⟩))
    rw [hf r.left (fun _ h => hi (List.mem_append.mpr (.inl h))),
        hf r.right (fun _ h => hi (List.mem_append.mpr (.inr h)))]
  exact ⟨⟨fun a r hr => (hl r hr).mp (a r hr),fun a r hr => (hl r hr).mpr (a r hr)⟩,
    hf p.minimize (fun _ ht => List.mem_append.mpr (.inl ht))⟩

def fill (u : ↥(columns p) → ℝ) (k : Key E D) : ℝ :=
  if h : k ∈ columns p then u ⟨k,h⟩ else 0

theorem real_finite (c : ℝ) :
    c ∈ realCosts p ↔ ∃ u : ↥(columns p) → ℝ,
      RealHolds p.rows (fill p u) ∧ p.minimize.real (fill p u) = c := by
  constructor
  · rintro ⟨x,hx,hc⟩
    let u : ↥(columns p) → ℝ := fun k => x k.val
    have h : ∀ k ∈ columns p, x k = fill p u k := by
      intro k hk
      rw [fill,dite_eq_left hk]
    obtain ⟨he,ht⟩ := columns_determine p x (fill p u) h
    exact ⟨u,he.mp hx,ht.symm.trans hc⟩
  · rintro ⟨u,hu,hc⟩
    exact ⟨fill p u,hu,hc⟩

section Roots
variable {V : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] [QCode V] [QCode E] [QCode D]
  (g : Net V E D) (a : Front E D) (av : Finset E → ℚ) (es : List E)

theorem original_mem (n : ℕ) (e : E) :
    R67.Matrix.Id.original e ∈ columns (sparse g a av es n) := by
  let r : Line (Key E D) := ⟨Form.var (.original e),Form.constant 1⟩
  have hr : r ∈ (blockMatrix g a av es n).rows := by
    refine List.mem_append.mpr (.inl ?_)
    exact List.mem_flatMap.mpr ⟨e,mem_serial.mpr (mem_univ e),List.mem_cons_self ..⟩
  have hm : (⟨trim r.left,trim r.right⟩ : Line (Key E D)) ∈ (sparse g a av es n).rows :=
    List.mem_map.mpr ⟨r,hr,rfl⟩
  refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(.original e,1),?_,rfl⟩)
  refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,hm,?_⟩))
  exact List.mem_append.mpr (.inl (by simp [trim,r,Form.var]))

end Roots

theorem sheet_original_mem (s : Tempo.Source.Sheet) (e : s.a.ID) :
    R67.Matrix.Id.original e ∈ columns (compressed s) :=
  original_mem s.a.core (ledger s.a.core) (avg s.a.core) (Orders.order s.a.ID)
    (R65.depth Sale.M) e

end
end R65.Journal.Spar
