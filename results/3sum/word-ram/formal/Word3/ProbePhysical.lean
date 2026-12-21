import Word3.ProbeRestore

/-! From an actual shifted provider to the unique bit extension, including
the receiver recovered from that extension. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe.Phys
open Orbit Orbit.Shifts Finset
open scoped Classical

variable {G T H A J I : Type} {k n : ℕ}
  [Fintype G] [DecidableEq G] [Fintype T] [Fintype H] [Fintype A] [Fintype J]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  (p : ℕ) [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
  (b : Block G T H (A × J) A k) (ids : I → Fin b.batches)
  (R : Rows I n k) (g : Binary n) (t : I → Tag k)

abbrev Tape (I T H A J : Type) := I → Numeric T H (A × J) A

def entries (z : I → Mark G k) : Tape I T H A J := fun i => decode p b (ids i) (z i)

def row (v : Tape I T H A J) : Row I T H A J :=
  (fun i => ((v i).2.1.1,(v i).2.1.2.1),fun i => ((v i).1,(v i).2.1.2.2))

def snd (v : Tape I T H A J) : Hi I H A := fun i => (v i).2.2
def first (v : Tape I T H A J) : Hi I H A := (row v).1 + snd v
def fields (v : Tape I T H A J) : Row I T H A J := (first v,(row v).2)

def tags (z : I → Mark G k) : I → Tag k := fun i => (z i).1

def advance (z : I → Mark G k) : I → Mark G k := fun i =>
  ((z i).1 + (action R g i).2,move b.design.1 (action R g i).1 (z i).2)

def takeFree (v : I → Mark G k) : FreeStrings b.design R g t :=
  fun i q => (v i).2 q.val.1 q.val.2

def previous (x : Row I T H A J) (y : Hi I H A)
    (u : FreeStrings b.design R g t) : I → Mark G k := fun i =>
  (t i,move b.design.1 (action R g i).1 (restore p b ids R g t x y u i))

omit [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq T] [DecidableEq H]
    [DecidableEq G] [DecidableEq A] [DecidableEq J] in
theorem decode_parts (z : I → Mark G k) (i : I) :
    tagAt b ids (row (entries p b ids z)) i = b.tag (z i).1 ∧
    rowAt b ids (row (entries p b ids z)) i =
      encode p b.common b.row false (b.design.2 (z i).1) (z i).2 ∧
    srcAt b ids (-snd (entries p b ids z)) i =
      encode p b.common b.src true (b.design.2 (z i).1) (z i).2 := by
  simp only [row,entries,snd,tagAt,rowAt,srcAt,decode,payload,Prod.fst_add,
    Prod.snd_add,Pi.neg_apply,neg_neg,add_sub_cancel_right]
  exact ⟨trivial, add_sub_cancel_right _ _,trivial⟩

omit [Fintype T] [DecidableEq T] in
theorem real_fit (z : I → Mark G k)
    (ho : ∀ i, provider p b (z i)) (hn : ∀ i, provider p b (advance b R g z i)) :
    Fits p b ids R g (tags z) (row (entries p b ids z))
      (-snd (entries p b ids (advance b R g z))) := by
  intro i
  let v := advance b R g z
  refine ⟨(decode_parts p b ids z i).1,?_⟩
  change raw b ids (row (entries p b ids z)) (-snd (entries p b ids v)) i ∈ _
  rw [raw,(decode_parts p b ids z i).2.1,(decode_parts p b ids v i).2.2]
  have h1 := (valid_picks p b.common b.row b.src _ _ _ _ (ho i)).1
  have h2 := (valid_picks p b.common b.row b.src _ _ _ _ (hn i)).2
  exact (actual_match p b.common b.row b.src _ _ (offset b.design R g i) _ _ h1 h2 rfl).1

omit [Fintype T] [DecidableEq T] in
theorem restore_real (z : I → Mark G k)
    (ho : ∀ i, provider p b (z i)) (hn : ∀ i, provider p b (advance b R g z i)) (i : I) :
    restore p b ids R g (tags z) (row (entries p b ids z))
      (-snd (entries p b ids (advance b R g z)))
      (takeFree b R g (tags z) (advance b R g z)) i = (advance b R g z i).2 := by
  let v := advance b R g z
  let s := oldLayout b.design (tags z) i
  let t' := newLayout b.design R g (tags z) i
  let r := offset b.design R g i
  let word := Function.uncurry (v i).2
  have h1 := (valid_picks p b.common b.row b.src _ _ _ _ (ho i)).1
  have h2 := (valid_picks p b.common b.row b.src _ _ _ _ (hn i)).2
  have he := (actual_match p b.common b.row b.src s t' r _ _ h1 h2 rfl).2
  unfold restore
  rw [raw,(decode_parts p b ids z i).2.1,(decode_parts p b ids v i).2.2]
  dsimp only
  change Function.curry (merge (moved s r) (source t')
      (views p b.common b.row b.src s t' r
        (encode p b.common b.row false s (z i).2,encode p b.common b.src true t' (v i).2)).1
      (views p b.common b.row b.src s t' r
        (encode p b.common b.row false s (z i).2,encode p b.common b.src true t' (v i).2)).2
      (takeFree b R g (tags z) v i)) = (v i).2
  rw [he]
  exact congrArg Function.curry
    ((splitEquiv (moved s r) (source t')).symm_apply_apply word)

omit [Fintype T] [DecidableEq T] in
theorem previous_real (z : I → Mark G k)
    (ho : ∀ i, provider p b (z i)) (hn : ∀ i, provider p b (advance b R g z i)) :
    previous p b ids R g (tags z) (row (entries p b ids z))
      (-snd (entries p b ids (advance b R g z)))
      (takeFree b R g (tags z) (advance b R g z)) = z := by
  funext i
  unfold previous
  rw [restore_real p b ids R g z ho hn i]
  refine Prod.ext rfl ?_
  change move b.design.1 (action R g i).1 (move b.design.1 (action R g i).1 (z i).2) = _
  rw [←move_add,twice,move_zero]

omit [Fintype T] [DecidableEq T] in
theorem result_real (z : I → Mark G k)
    (ho : ∀ i, provider p b (z i)) (hn : ∀ i, provider p b (advance b R g z i)) :
    result p b ids R g (tags z) (row (entries p b ids z))
      (-snd (entries p b ids (advance b R g z)))
      (takeFree b R g (tags z) (advance b R g z)) =
      fields (entries p b ids (advance b R g z)) := by
  have he (i : I) := restore_real p b ids R g z ho hn i
  simp only [result,translatedRow,rowValue,he,Pi.neg_apply,sub_neg_eq_add]
  rfl

end Word3.Probe.Phys
