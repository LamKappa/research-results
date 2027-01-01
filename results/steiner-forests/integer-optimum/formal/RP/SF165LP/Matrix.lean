import RP.SF165LP.MatrixKeys
import RP.SF165LP.MatrixRows

/-!
Exact projection of the finite journal matrix. The two directions retain
the whole input vector, including any unused or redundant coordinates.
-/
namespace R65.Journal
noncomputable section
open R67 R67.Matrix Finset
open scoped Classical

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] [DecidableEq D]
  [QCode V] [QCode E] [QCode D]
  (g : Net V E D) (a : R67.Front E D) (av : Finset E → ℚ) (es : List E)

omit [DecidableEq D] [QCode V] [QCode E] [QCode D] in
theorem assemble_refund {P : Finset E} (X x : E → ℚ) (f : D → E → ℚ) (w : Mask D → ℚ)
    (A : ℚ) (kids : Sale.Slot → Values E D) (hw : fits g es P w) :
    refund g es P (assemble X x f w A kids) = w := by
  funext i
  rw [refund]
  split
  · rfl
  next h =>
    have h1 := le_of_not_gt (mt (available g es).mpr h)
    exact le_antisymm (hw _).1 ((hw i).2.trans
      (mul_nonpos_of_nonneg_of_nonpos Sale.ref_pos.le h1))

omit [DecidableEq D] in
theorem tree_sound (n : ℕ) (P : Finset E) (z : Values E D)
    (hz : holds (tree g a av es n P) z) :
    lift g a av es n P (edges z) := by
  induction n generalizing P z with
  | zero => exact (valid_equiv g).mpr ⟨_,(supports_eq g).mp hz⟩
  | succ n ih =>
    obtain ⟨hv,hh⟩ := (tree_step g a av es).mp hz
    refine ⟨(valid_equiv g).mpr ⟨_,hv⟩,?_⟩
    intro hp
    obtain ⟨hc,ha,hk⟩ := hh hp
    refine ⟨refund g es P z,z .top,hc,ha,?_⟩
    intro t
    obtain ⟨hs,hr,hd⟩ := hk t
    exact ⟨_,hs,hr,ih _ _ hd⟩

omit [DecidableEq D] in
theorem tree_complete (n : ℕ) (P : Finset E) (x : E → ℚ)
    (hx : lift g a av es n P x) :
    ∃ z, edges z = x ∧ holds (tree g a av es n P) z := by
  induction n generalizing P x with
  | zero =>
    obtain ⟨f,hf⟩ := (valid_equiv g).mp hx
    exact ⟨address 0 x f 0 0 0,rfl,(supports_eq g).mpr hf⟩
  | succ n ih =>
    rw [lift] at hx
    obtain ⟨hs,hh⟩ := hx
    obtain ⟨f,hf⟩ := (valid_equiv g).mp hs
    by_cases hp : g.serves P
    · exact ⟨address 0 x f 0 0 0,rfl,
        (tree_step g a av es).mpr ⟨hf,fun hn => (hn hp).elim⟩⟩
    obtain ⟨w,A,hb,ha,hk⟩ := hh hp
    choose y hy using hk
    choose z hz using fun t => ih _ _ (hy t).2.2
    refine ⟨assemble 0 x f w A z,rfl,(tree_step g a av es).mpr ?_⟩
    rw [assemble_refund g es 0 x f w A z hb]
    refine ⟨hf,fun _ => ⟨hb,ha,?_⟩⟩
    intro t
    rw [assemble_child,(hz t).1]
    exact ⟨(hy t).1,(hy t).2.1,(hz t).2⟩

omit [DecidableEq D] in
theorem matrix_spec (n : ℕ) (X : E → ℚ) :
    projection g a av es n X ↔
      ∃ z, original z = X ∧ holds (matrix g a av es n).rows z := by
  constructor
  · rintro ⟨hb,x,hx,hs,hh⟩
    obtain ⟨f,hf⟩ := (valid_equiv g).mp hs
    by_cases hp : g.possible
    · obtain ⟨y,hy,hk⟩ := hh hp
      obtain ⟨t,ht,hu⟩ := tree_complete g a av es n g.free y hk
      refine ⟨address X x f 0 0 (fun _ => t),rfl,
        (matrix_rows g a av es).mpr ⟨hb,hx,hf,fun _ => ⟨?_,hu⟩⟩⟩
      change ∀ e, edges t e ≤ x e
      rw [ht]
      exact hy
    exact ⟨address X x f 0 0 0,rfl,
      (matrix_rows g a av es).mpr ⟨hb,hx,hf,fun h => (hp h).elim⟩⟩
  rintro ⟨z,rfl,hz⟩
  obtain ⟨hb,hx,hf,hh⟩ := (matrix_rows g a av es).mp hz
  refine ⟨hb,edges z,hx,(valid_equiv g).mpr ⟨_,hf⟩,?_⟩
  intro hp
  obtain ⟨hy,hk⟩ := hh hp
  exact ⟨_,hy,tree_sound g a av es n _ _ hk⟩

omit [DecidableEq D] in
theorem matrix_objective (n : ℕ) :
    (matrix g a av es n).minimize = total g R67.Matrix.Id.original := rfl

omit [DecidableEq D] in
theorem matrix_eval (n : ℕ) (z : Values E D) :
    (matrix g a av es n).minimize.eval z = g.value (original z) :=
  total_eq g _ _

omit [DecidableEq D] in
theorem matrix_cost (n : ℕ) (c : ℚ) :
    c ∈ ValuesOf (matrix g a av es n) ↔
      ∃ X, projection g a av es n X ∧ g.value X = c := by
  constructor
  · rintro ⟨z,hz,hc⟩
    exact ⟨original z,(matrix_spec g a av es n _).mpr ⟨z,rfl,hz⟩,
      (matrix_eval g a av es n z).symm.trans hc⟩
  rintro ⟨X,hx,hc⟩
  obtain ⟨z,rfl,hz⟩ := (matrix_spec g a av es n _).mp hx
  exact ⟨z,hz,(matrix_eval g a av es n z).trans hc⟩

end
end R65.Journal
