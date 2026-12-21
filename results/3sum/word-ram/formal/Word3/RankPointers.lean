import Word3.RankBounds

namespace Word3.Rank.Deploy
open Word3.Ram FieldRam DotRam
variable {p k s w : ℕ} [hp : Fact p.Prime] {J : Job p k} {m : Store}

def readFields : Code :=
  .seq (readMeta 9 3) <|
  .seq (readMeta 10 45) <|
  .seq (readMeta 12 2) <|
  .seq (readMeta 14 49) (readMeta 15 23)

structure RawFields (J : Job p k) (m : Store) : Prop where
  start : m 0 = J.B
  coeffEnd : m 3 = space p J.dim (2*k)
  dim : m 45 = J.dim
  scratch : m 2 = ApplyRam.words p J.dim (2*k) J.total
  origin : m 49 = ApplyRam.source p J.dim (2*k)
  total : m 23 = J.total

theorem fields_run (I : Store) (r : ℕ) (h : J.Regions s w)
    (h0 : m 0 = J.B)
    (layout : Raw.metadata p J.dim (2*k) J.total (Word3.Ram.Relocate.view J.B m)) :
    ∃ out, Run I r s w readFields m out 254 ∧ RawFields J out ∧
      ∀ i, 60 ≤ i → out i = m i := by
  have ord := h.order
  have := h.digitsAddr
  have := h.dimension
  have := h.relativeEnd
  have := h.rawLength
  have := h.re
  have hb : 9 ≤ J.B := by omega
  have hs : s ≤ w := h.short
  obtain ⟨u,r₁,g₁,f₁⟩ := read_meta (b := J.B) (i := 9) (j := 3)
    (n := space p J.dim (2*k)) I r hs (by decide) (by omega) hb (by omega) h0 layout.key (by omega)
  obtain ⟨v,r₂,g₂,f₂⟩ := read_meta (b := J.B) (i := 10) (j := 45)
    (n := J.dim) I r hs (by decide) (by omega) hb (by omega)
    ((f₁ 0 (by decide) (by decide)).trans h0)
    ((f₁ _ (by omega) (by omega)).trans layout.width) (by omega)
  have fv (i) (hi : i=0 ∨ 60 ≤ i) : v i = m i :=
    (f₂ _ (by omega) (by omega)).trans (f₁ _ (by omega) (by omega))
  obtain ⟨a,r₃,g₃,f₃⟩ := read_meta (b := J.B) (i := 12) (j := 2)
    (n := ApplyRam.words p J.dim (2*k) J.total) I r hs (by decide) (by omega) hb (by omega)
    ((fv _ (by decide)).trans h0) ((fv _ (by omega)).trans layout.dest) (by omega)
  have fa (i) (hi : i=0 ∨ 60 ≤ i) : a i = m i :=
    (f₃ _ (by omega) (by omega)).trans (fv _ hi)
  obtain ⟨b,r₄,g₄,f₄⟩ := read_meta (b := J.B) (i := 14) (j := 49)
    (n := ApplyRam.source p J.dim (2*k)) I r hs (by decide) (by omega) hb (by omega)
    ((fa _ (by decide)).trans h0) ((fa _ (by omega)).trans layout.matrix)
    (by unfold ApplyRam.source;omega)
  have fb (i) (hi : i=0 ∨ 60 ≤ i) : b i = m i :=
    (f₄ _ (by omega) (by omega)).trans (fa _ hi)
  obtain ⟨z,r₅,g₅,f₅⟩ := read_meta (b := J.B) (i := 15) (j := 23)
    (n := J.total) I r hs (by decide) (by omega) hb (by omega)
    ((fb _ (by decide)).trans h0) ((fb _ (by omega)).trans layout.count) (by omega)
  refine ⟨z,.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ r₅))),?_,fun i hi =>
    (f₅ _ (by omega) (by omega)).trans (fb _ (by omega))⟩
  constructor
  · exact (f₅ _ (by decide) (by decide)).trans ((fb _ (by decide)).trans h0)
  · rw [f₅ _ (by decide) (by decide),f₄ _ (by decide) (by decide),
      f₃ _ (by decide) (by decide),f₂ _ (by decide) (by decide),g₁]
  · rw [f₅ _ (by decide) (by decide),f₄ _ (by decide) (by decide),f₃ _ (by decide) (by decide),g₂]
  · rw [f₅ _ (by decide) (by decide),f₄ _ (by decide) (by decide),g₃]
  · rw [f₅ _ (by decide) (by decide),g₄]
  · exact g₅

def relocateFields (p k : ℕ) [Fact p.Prime] : List Instr :=
  [.bin 49 .add 49 0, .bin 22 .mul 23 45, .bin 22 .add 49 22,
   .bin 2 .add 0 2, .const 4 (↑(Raw.slot p (2*k)+1) : ℤ), .bin 25 .add 2 4,
   .const 4 (FieldRam.dest p (2*k)),.bin 3 .sub 3 4, .bin 3 .div 3 45]

structure BaseFields (J : Job p k) (m : Store) : Prop where
  origin : m 0 = J.B
  height : m 3 = J.H
  rows : m 22 = J.rows
  total : m 23 = J.total
  ids : m 25 = J.ids
  dim : m 45 = J.dim
  digits : m 49 = J.digits

theorem relocate_run (I : Store) (r : ℕ) (h : J.Regions s w) (f : RawFields J m) :
    ∃ out, Run I r s w (block (relocateFields p k)) m out 154 ∧ BaseFields J out ∧
      ∀ i, 60 ≤ i → out i = m i := by
  let vals : List ℤ := [J.digits,↑(J.total*J.dim),J.rows,
    ↑(J.B + ApplyRam.words p J.dim (2*k) J.total),↑(Raw.slot p (2*k)+1),J.ids,
    FieldRam.dest p (2*k),↑(J.H*J.dim),J.H]
  have ord := h.order
  have hd := h.dim
  have hD : ApplyRam.source p J.dim (2*k) + J.B = J.digits := Nat.add_comm _ _
  have hE : J.digits + J.total*J.dim = J.rows := h.digitsEnd
  have hI : J.B+ApplyRam.words p J.dim (2*k) J.total+(Raw.slot p (2*k)+1) = J.ids := by
    rw [← Nat.add_assoc]
  have hB := h.digitsAddr
  have hZ : space p J.dim (2*k) = FieldRam.dest p (2*k) + J.H*J.dim := rfl
  have hHi := h.height
  have hdiv : J.H*J.dim/J.dim = J.H := Nat.mul_div_cancel _ hd
  have he : (↑(space p J.dim (2*k)) : ℤ) - ↑(FieldRam.dest p (2*k)) = ↑(J.H*J.dim) := by omega
  have hrun : Ready I r s w m (relocateFields p k) vals := by
    simp only [Ready,relocateFields,vals,Instr.access,Instr.dest,Instr.value,Op.eval,Ram.set,
      ↓reduceIte, Nat.reduceEqDiff, f.start,f.coeffEnd,f.dim,f.scratch,f.total,f.origin,
      Int.natAbs_natCast]
    simp only [← Int.natCast_mul,← Int.natCast_add,hD,hE,hI,he,
      ite_eq_right (show (↑J.dim : ℤ) ≠ 0 by omega),← Int.natCast_ediv,hdiv]
    simp only [true_and,and_true]
    omega
  refine ⟨_,block_run hrun,?_,fun i hi => after_fixed (by simp [relocateFields,Fixed];omega) _ _⟩
  constructor <;> simp [after,relocateFields,vals,Instr.dest,Ram.set,f.start,f.total,f.dim]

end Word3.Rank.Deploy
