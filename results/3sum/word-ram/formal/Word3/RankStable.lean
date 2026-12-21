import Word3.RankDirectory

/-! Address ranges shared by all row phases. Only the counters and packed
label arrays change between rows. Input representatives, the shift data,
the original digit matrix and the full table of candidate rows stay live. -/

namespace Word3.Rank.Deploy
open Word3.Ram Collision FieldRam
variable {p k s w : ℕ} [hp : Fact p.Prime] {J : Job p k} {m u v : Store}

namespace Job

def inputSlot (J : Job p k) (i : ℕ) :=
  (header k ≤ i ∧ i < header k+8) ∨ (header k+13 ≤ i ∧ i < header k+15) ∨
  i = header k+19 ∨ (reps k ≤ i ∧ i < J.O) ∨ (J.M ≤ i ∧ i < J.B)

def retainedSlot (J : Job p k) (i : ℕ) :=
  J.inputSlot i ∨ i = header k+11 ∨
  (header k+15 ≤ i ∧ i < header k+24) ∨ (header k+27 ≤ i ∧ i ≤ header k+32) ∨
  (22 ≤ i ∧ i < 34) ∨ i=45 ∨ i=49 ∨ (J.B ≤ i ∧ i < J.ids)

def unchanged (J : Job p k) (m u : Store) : Prop := ∀ i, J.inputSlot i → u i = m i

def preserve (J : Job p k) (m u : Store) : Prop := ∀ i, J.retainedSlot i → u i = m i

structure Cache (J : Job p k) (m : Store) : Prop where
  inputs : J.Given m
  blocks : m (header k+19) = J.blocks
  saved : J.Saved m
  directory : J.Directory m
  projections : J.Tables m

omit hp in
theorem unchanged.kept (e : J.unchanged m u) : Kept m u k J.n J.x J.size :=
  ⟨fun _ hi hj => e _ (Or.inl ⟨hi,hj⟩),fun _ hi hj => e _ (Or.inr (Or.inl ⟨hi,hj⟩)),
    fun _ hi hj => e _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi,hj⟩)))),
    fun _ hi hj => e _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨hi,hj⟩))))⟩

omit hp in
theorem unchanged.trans (e : J.unchanged m u) (e' : J.unchanged u v) :
    J.unchanged m v := fun _ hi => (e' _ hi).trans (e _ hi)

theorem preserve.trans (e : J.preserve m u) (e' : J.preserve u v) :
    J.preserve m v := fun _ hi => (e' _ hi).trans (e _ hi)

theorem preserve.inputs (e : J.preserve m u) :
    J.unchanged m u := fun _ hi => e _ (Or.inl hi)

theorem primaries_move {l r a : ℕ} {x : Fin l → ℤ}
    (h : Primaries m r a x) (h0 : u r = m r)
    (he : ∀ i < l, u (a+i) = m (a+i)) : Primaries u r a x :=
  ⟨h0.trans h.1,fun i => (he _ (i.isLt.trans_le (primaries_length _))).trans (h.2 i)⟩

omit hp in
theorem Given.move (valid : J.Valid) (h : J.Given m) (e : J.unchanged m u) : J.Given u := by
  have ha := valid.admissible.lengthA
  have hb := valid.admissible.lengthB
  have hc := valid.admissible.lengthC
  have he (i) (hi : reps k ≤ i) (hj : i < reps k+3*J.n) : u i = m i :=
    e _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi,hj⟩))))
  have header' (i) (hi : header k ≤ i)
      (hj : i < header k+8 ∨ i=header k+13 ∨ i=header k+14) : u i = m i :=
    e _ (by unfold inputSlot;omega)
  obtain ⟨h,blocks⟩ := h
  refine ⟨⟨primaries_move h.left (header' _ (by omega) (by omega))
      (fun i hi => he _ (by omega) (by omega)),
    primaries_move h.right (header' _ (by omega) (by omega))
      (fun i hi => he _ (by omega) (by omega)),
    primaries_move h.target (header' _ (by omega) (by omega))
      (fun i hi => he _ (by omega) (by omega)),
    (header' _ (by omega) (by omega)).trans h.bits,
    (header' _ (by omega) (by omega)).trans h.high,
    (header' _ (by omega) (by omega)).trans h.middle,
    (header' _ (by omega) (by omega)).trans h.tail,
    (header' _ (by omega) (by omega)).trans h.levels,
    (header' _ (by omega) (by omega)).trans h.matrixBase,
    (header' _ (by omega) (by omega)).trans h.matrixWords⟩,?_⟩
  exact (e _ (Or.inr (Or.inr (Or.inl rfl)))).trans blocks

theorem of_raw (h : Matrix p J.b (J.n^J.κ) k J.B J.x J.q m) : J.Tables m := by
  constructor
  · intro i j
    simpa only [Word3.Ram.Relocate.view, digits,all,dim,Nat.add_assoc] using h.digits i j
  intro j i
  change Fin (J.x.a+J.x.b+J.x.c) at i
  cases i using Fin.addCases with
  | left i =>
    cases i using Fin.addCases with
    | left i =>
      simpa only [Word3.Ram.Relocate.view,rows,dim,total,all,Raw.allVectors,
        Fin.val_castAdd, Fin.append_left,Function.comp_apply,Nat.add_assoc] using h.projected.left j i
    | right i =>
      simpa only [Word3.Ram.Relocate.view,rows,dim,total,all,Raw.allVectors,Fin.val_natAdd,
        Fin.val_castAdd, Fin.append_left,Fin.append_right,Function.comp_apply,Nat.add_assoc] using
        h.projected.right j i
  | right i =>
    simpa only [Word3.Ram.Relocate.view,rows,dim,total,all,Raw.allVectors,Fin.val_natAdd,
      Fin.append_right,Function.comp_apply,Nat.add_assoc] using h.projected.target j i

theorem Tables.move (h : J.Tables m) (region : J.Regions s w)
    (e : ∀ i, J.B ≤ i → i < J.ids → u i = m i) : J.Tables u := by
  have ord := region.order
  constructor
  · intro i j
    have ht := Nat.mul_le_mul_right J.dim i.isLt
    rw [Nat.succ_mul] at ht
    have he := region.digitsEnd
    change i.val*J.dim+J.dim ≤ J.total*J.dim at ht
    have hj : j.val < J.dim := j.isLt
    exact (e (J.digits+i.val*J.dim+j.val) (by omega) (by omega)).trans (h.values i j)
  intro i j
  have ht := Nat.mul_le_mul_right J.total i.isLt
  rw [Nat.succ_mul] at ht
  have he := region.rowEnd
  exact (e _ (by omega) (by omega)).trans (h.projections i j)

end Job
end Word3.Rank.Deploy
