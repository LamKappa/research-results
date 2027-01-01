import RP.SF165LP.SparSize

/-! Uniform bounds on the other local rows. The observed signature count
is bounded by the number of records, already sufficient here. -/
namespace R65.Journal.Spar
noncomputable section
open R67 R67.Matrix Finset
open scoped Classical

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] [QCode V] [QCode E] [QCode D]
  (g : Net V E D) (a : R67.Front E D) (av : Finset E → ℚ) (es : List E)

omit [Fintype D] [DecidableEq E] [QCode D] in
theorem size_root : size (root E D) ≤ Fintype.card E * 5 := by
  rw [root,← card_univ (α:=E)]
  exact size_each_le _ _ (fun _ _ => le_rfl)

omit [Fintype D] [DecidableEq E] [QCode D] in
theorem size_edgeGate (σ : Key E D → Key E D) :
    size (edgeGate E D σ) ≤ Fintype.card E * 3 := by
  rw [edgeGate,← card_univ (α:=E)]
  exact size_each_le _ _ (fun _ _ => le_rfl)

omit [QCode E] [QCode V] in
theorem size_caps (P : Finset E) :
    size (caps g es P) ≤ (Fintype.card E * Fintype.card V) * 4 := by
  rw [caps]
  exact (size_each_le _ _ (m:=4) (fun _ _ => le_rfl)).trans
    (Nat.mul_le_mul_right _ (observed_bound g es P))

omit [QCode V] in
theorem size_charges (P : Finset E) :
    size (charges g a av es P) ≤ 3 * Fintype.card E + Fintype.card E * Fintype.card V + 6 := by
  have ho := observed_bound g es P
  unfold Net.letterBound at ho
  simp only [charges,size_cons,size_nil,Form.plus,Form.constant,Form.var,Form.times,
    Form.shift,total,earnings,Form.sum,List.length_append,List.length_cons,List.length_nil,
    List.length_map,length_serial,card_univ]
  omega

omit [QCode V] in
theorem size_across (P : Finset E) (t : Sale.Slot) :
    size (across g a es P t) ≤ 5 * Fintype.card E + Fintype.card E * Fintype.card V + 1 := by
  have ho : ((invoice g a es P t).claim ∩ observed g es P).card ≤ Net.letterBound V E :=
    (card_le_card inter_subset_right).trans (observed_bound g es P)
  unfold Net.letterBound at ho
  have he := size_edgeGate (emb t : Key E D → Key E D)
  simp only [across,size_append,size_cons,size_nil,Form.plus,Form.rename,total,claimForm,
    Form.sum,List.length_append,List.length_map,length_serial,card_univ]
  omega

def scale (V E D : Type) [Fintype V] [Fintype E] [Fintype D] :=
  (1 + Fintype.card V + Fintype.card E + Fintype.card D)^2

omit [QCode V] [QCode E] [QCode D] [DecidableEq V] [DecidableEq E] in
theorem scale_ge :
    1 ≤ scale V E D ∧ Fintype.card E ≤ scale V E D ∧
      Fintype.card E * Fintype.card V ≤ scale V E D := by
  unfold scale
  generalize Fintype.card E = m
  generalize Fintype.card V = v
  generalize Fintype.card D = d
  rw [pow_two]
  have h1 : 1 ≤ 1+v+m+d := by omega
  have h2 : m ≤ 1+v+m+d := by omega
  have h3 : v ≤ 1+v+m+d := by omega
  exact ⟨Nat.mul_le_mul h1 h1,by simpa only [Nat.mul_one] using Nat.mul_le_mul h2 h1,
    Nat.mul_le_mul h2 h3⟩

theorem size_support_scale (P : Finset E) :
    size (supportRows g P) ≤ 16 * scale V E D := by
  apply (size_support g P).trans
  unfold scale
  generalize Fintype.card E = m
  generalize Fintype.card V = v
  generalize Fintype.card D = d
  nlinarith

omit [QCode V] in
theorem size_local (P : Finset E) :
    size (caps g es P ++ charges g a av es P) ≤ 14 * scale V E D := by
  rw [size_append]
  have h1 := size_caps g es P
  have h2 := size_charges g a av es P
  obtain ⟨h3,h4,h5⟩ := scale_ge (V:=V) (E:=E) (D:=D)
  omega

omit [QCode V] in
theorem size_across_scale (P : Finset E) (t : Sale.Slot) :
    size (across g a es P t) ≤ 7 * scale V E D := by
  have h1 := size_across g a es P t
  obtain ⟨h3,h4,h5⟩ := scale_ge (V:=V) (E:=E) (D:=D)
  omega

end
end R65.Journal.Spar
