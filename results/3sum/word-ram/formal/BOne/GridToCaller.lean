import BOne.ReadLayer

/-! The caller now needs only single-grid evaluations of equation (1)
on physically readable data. It does not give the evaluator any saved
answer. There are constantly many evaluations, all with separate
output slots and the same mutable work area. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8700
set_option synthInstance.maxSize 12288
namespace BOne.Window.Board
open Word3 Word3.Ram
variable {κ p m k w U cut : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}
local notation "V" => Board T w U cut
local notation "P" => packed T w U cut
local notation "G" => Grid T w U cut

theorem outside (b : V) : b.K+b.r.rows ≤ b.low :=
  (b.segment .lhs).1.trans ((Nat.le_add_right ..).trans
    ((b.segment .lhs).2.trans (Nat.le_add_right ..)))

theorem result_free : Fill.Free P K (fun b => b.r.rows) := by
  constructor
  · intro b D y h
    have e : b.K+b.r.rows ≤ b.endAt :=
      (b.segment .lhs).1.trans ((Nat.le_add_right ..).trans (b.segment .lhs).2)
    exact ⟨le_rfl,e.trans ((Nat.le_add_right ..).trans (b.room.trans h.1.enter.space))⟩
  · intro b D y z h e
    refine ⟨⟨⟨h.1.enter.source,h.1.enter.len,h.1.enter.space,?_⟩,?_⟩,?_⟩
    · exact (e _ (.inl b.lo)).trans h.1.enter.sizeWord
    · intro l hl i
      exact (e _ (.inr ((b.segment l).1.trans (Nat.le_add_right ..)))).trans
        (h.1.contents l hl i)
    · intro j hj i
      have q := (b.segment .lhs).1.trans ((Nat.le_add_right ..).trans (b.after_bank j .lhs))
      exact (e _ (.inr (q.trans (Nat.le_add_right ..)))).trans (h.2 j hj i)

theorem entry_correct (b : V) {y : Store} (h : Fill.Installed y b.K b.entry) :
    b.r.Result b.K y := by
  intro i _ u
  have e := h (b.r.offset i u)
  rw [Page.offset_nat,←Nat.add_assoc] at e
  unfold entry key at e
  rw [(b.r.correct i u).1,(b.r.correct i u).2] at e
  have q : Size.Exact (p:=p) (m:=m) (s:=b.r.depth) (fun D z y => D.raw z y) :=
    fun _ _ _ => rfl
  exact e.trans (b.r.answer q _ (Grouped.key_mem _ i) u)

theorem return_rows (large : minimum p ≤ cut) : Does P bill Done := by
  have v : Embeds P (ctx T w U cut) id := (back 3).chain prior
  have l : Fill.Local P (fun b => b.r.rows) entry :=
    fun e _ hi => entry_fast e large hi
  have g := Fill.start result_free (v.nat base_fast) (v.nat rows_fast) l
  apply (g.imp (Q:=Done) (fun _ q => entry_correct _ q.2.2)).widen
  intro b
  exact b.r.entries.trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt b.r.x.positive)
    (by decide : Seven.memBits ≤ Physical.Task.steps))

def Sheets (T : Setup.Rig κ p m k) (w U cut : ℕ) :=
  minimum p ≤ cut ∧ ∀ i, Does (Grid T w U cut) bill (Saved i)

theorem compiled (h : Sheets T w U cut) : Compiled T w U := by
  refine ⟨cut,?_⟩
  have a := collect h.2 Finset.univ
  have g : After T w U cut := repeat_two a (return_rows h.1) (fun _ => rfl)
    (fun _ => rfl) (fun _ q => q) (fun _ _ q => q)
  have h' := install (T:=T) (w:=w) (U:=U) (cut:=cut)
  have s : Does (ctx T w U cut) bill (finishAt 3) := h'.widen limit
  exact repeat_two s g (fun _ => rfl) (fun _ => rfl) (fun _ a => a) (fun _ _ q => q)

theorem linked (h : Sheets T w (Main.U κ p w) cut) :
    ∃ (c : Code) (d C : ℕ), 0 < d ∧ 0 < C ∧ Dispatch.Checked c κ w d C := by
  obtain ⟨d⟩ := users (compiled h)
  exact Main.linked _ _ d.trials d.terminal

end BOne.Window.Board
