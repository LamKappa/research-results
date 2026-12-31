import RP.SF167.DeskScanner

/-! Two-price search by attaching a private leaf at each possible claim.
The leaf has the full scale p and a private entry toll p-q. The inherited
band tables therefore retain their exact original scale and all their
collision checks. No private edge is subsequently bought. -/

namespace R65.Stop.Leaf
noncomputable section
open Finset R67 R67.Net R67.Net.Band
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F : Finset E} {S B U : Finset V} {x y : V}
    {p q : V → ℚ} {M : Finset (E ⊕ V)} {Z : Finset (V ⊕ V)}

def price (p q : V → ℚ) (x : V) := max 0 (p x - q x)

def graph (g : Net V E D) (p q : V → ℚ) : Net (V ⊕ V) (E ⊕ V) D :=
  letI := g.data.codeV
  letI := g.data.codeE
  { data := ⟨inferInstance,inferInstance,g.data.names,inferInstance,inferInstance⟩
    ends := Sum.elim (fun e => (.inl (g.ends e).1, .inl (g.ends e).2)) (fun x => (.inl x,.inr x))
    ask := fun d => (.inl (g.ask d).1,.inl (g.ask d).2)
    cost := Sum.elim g.cost (price p q)
    nn := by
      rintro (e|x)
      · exact g.nn e
      exact le_max_left _ _ }

def pay (p : V → ℚ) (S : Finset V) : V ⊕ V → ℚ :=
  Sum.elim (fun _ => 0) (masked p S)

def leaves (S : Finset V) : Finset (V ⊕ V) := S.map Function.Embedding.inr
def attach (F : Finset E) (S : Finset V) := F.disjSum S

omit [DecidableEq E] [Fintype V] in
theorem pay_nn (hp : ∀ x, 0 ≤ p x) (S : Finset V) (v : V ⊕ V) : 0 ≤ pay p S v := by
  cases v with
  | inl => exact le_rfl
  | inr x => exact mask_pos hp S x

omit [DecidableEq V] [DecidableEq E] [Fintype V] in
@[simp] theorem leaf_mem : Sum.inr x ∈ leaves S ↔ x ∈ S := by simp [leaves]

omit [DecidableEq V] [DecidableEq E] [Fintype V] in
@[simp] theorem base_out : Sum.inl x ∉ leaves S := by simp [leaves]

omit [DecidableEq E] [Fintype V] in
theorem pay_eq (hx : x ∈ S) : pay p S (.inr x) = p x :=
  ite_eq_left hx

omit [DecidableEq E] [Fintype V] in
theorem to_leaves (h : ∀ v ∈ Z, 0 < pay p S v) :
    Z.toRight ⊆ S ∧ Z = leaves Z.toRight ∧ ∀ v ∈ Z.toRight, 0 < p v := by
  have hh : Z.toRight ⊆ S := by
    intro v hv
    by_contra hn
    exact (h _ (mem_toRight.mp hv)).ne (show (0:ℚ) = pay p S (.inr v) from (ite_eq_right hn).symm)
  refine ⟨hh,?_,fun v hv => (h _ (mem_toRight.mp hv)).trans_eq (pay_eq (hh hv))⟩
  ext v
  rcases v with x|x
  · exact iff_of_false (fun h' => (lt_irrefl (0:ℚ)) (h _ h')) base_out
  simp

omit [DecidableEq E] [Fintype V] in
theorem pay_total (hs : B ⊆ S) (p : V → ℚ) :
    value (pay p S) (leaves B) = ∑ v ∈ B, p v := by
  unfold R67.Net.Band.value
  rw [leaves,sum_map]
  exact sum_congr rfl fun _ hv => pay_eq (hs hv)

omit [DecidableEq E] [Fintype V] in
theorem pay_peak (hs : B ⊆ S) (p : V → ℚ) :
    peak (pay p S) (leaves B) = peak p B := by
  apply le_antisymm
  · apply peak_le (peak_nn _ _)
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    exact (pay_eq (hs hx)).trans_le (le_peak _ hx)
  exact peak_le (peak_nn _ _) fun x hx =>
    (pay_eq (p:=p) (hs hx)).symm.trans_le (le_peak _ (leaf_mem.mpr hx))

omit [DecidableEq E] in
theorem bill_attached (g : Net V E D) (F : Finset E) (B : Finset V)
    (h : ∀ v ∈ B, q v ≤ p v) :
    (graph g p q).bill (attach F B) = g.bill F + (∑ v ∈ B, p v) - ∑ v ∈ B, q v := by
  rw [bill,attach,sum_disjSum,add_sub_assoc,← sum_sub_distrib]
  exact congrArg (g.bill F + ·) (sum_congr rfl fun v hv => max_eq_right (sub_nonneg.mpr (h v hv)))

omit [DecidableEq V] [DecidableEq E] [Fintype V] in
theorem body (h : M ⊆ attach N S) : M.toLeft ⊆ N :=
  fun _ hv => inl_mem_disjSum.mp (h (mem_toLeft.mp hv))

omit [DecidableEq E] in
theorem bill_inside (h : ∀ v ∈ B, q v ≤ p v) (hb : B ⊆ M.toRight) :
    g.bill M.toLeft + (∑ v ∈ B, p v) - (∑ v ∈ B, q v) ≤ (graph g p q).bill M := by
  rw [← bill_attached g M.toLeft B h]
  apply bill_mono
  rintro (e|x) hv
  · exact mem_toLeft.mp (inl_mem_disjSum.mp hv)
  exact mem_toRight.mp (hb (inr_mem_disjSum.mp hv))

end
end R65.Stop.Leaf
