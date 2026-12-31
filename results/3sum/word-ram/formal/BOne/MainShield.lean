import BOne.MainBatch

/- Adapted from Word3/MainShield.lean in W1 for the B1 integer design. -/

/-! Live cells for one monomial. The two loop counters, data of
earlier carries, previously committed monomials and representative
indices remain in memory while the rank work area is reused. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1300
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 200000
namespace BOne.Main
open Word3
open Ram Carry Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
variable {j : Turn T w N K}

abbrev Index (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :=
  Bins.Batch.Ord (active T w N K) κ p

abbrev stage (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :=
  (batch T w N K).stage

abbrev parent (a : Index T w N K) : Turn T w N K := a.1.1
abbrev data (a : Index T w N K) := (parent a).x
abbrev carry (a : Index T w N K) := (parent a).q

def protectedAt (j : Turn T w N K) (i : ℕ) :=
  i < 22 ∨ Setup.front j.x ≤ i ∧ (keepKey j i ∨ place 4 j ≤ i)

def Shield (j : Turn T w N K) (s y : Store) :=
  ∀ i, protectedAt j i → y i = s i

theorem Shield.trans (a : Shield j s y) (b : Shield j y z) : Shield j s z :=
  fun i hi => (b i hi).trans (a i hi)

theorem guard_head (j : Turn T w N K) : 22 ≤ Setup.ranks j.x := by
  have a : 20 ≤ Setup.bank 7 j.x := j.1.scratch.trans (Setup.bank_low j.x 7)
  have b := two j.x
  unfold Setup.ranks
  omega

theorem shield_out {i : ℕ} (h : protectedAt j i) :
    i < weight j.x ∨ place 4 j ≤ i := by
  rcases h with h|⟨_,h|h⟩
  · exact .inl (h.trans_le ((guard_head j).trans (above j.x 1)))
  · exact .inl (low h)
  · exact .inr h

theorem Active.shield (r : Active j D s) (h : Shield j s y) : Active j D y := by
  apply r.move
  · rintro i (l|l) hi
    · exact h i (.inl (l.trans_le (by decide)))
    · exact h i (.inr ⟨l,.inl hi⟩)
  · exact fun i l _ => h _ (.inr ⟨(lower j 5).trans l,
      .inr ((monotone j.x (by decide : 4 ≤ 5)).trans l)⟩)

variable {a : Index T w N K}

theorem stage_active (h : (stage T w N K).ready a D s) : Active (parent a) D s :=
  (batch T w N K).inside.ready h

theorem Shield.protect (h : Shield (parent a) s y) :
    Columns.Protect (stage T w N K) (batch T w N K).producer.savedDuring a s y := by
  rintro i (l|⟨l,hi⟩)
  · exact h i (.inl l)
  apply h i
  refine .inr ⟨l,?_⟩
  rcases hi with (lo|hi)|hi
  · exact .inl lo
  · exact .inr ((monotone (data a) (by decide : 4 ≤ 8)).trans hi)
  · exact .inr ((monotone (data a) (by decide : 4 ≤ 6)).trans
      ((Nat.le_add_right ..).trans hi.1))

theorem stage_keep (r : (stage T w N K).ready a D s) (h : Shield (parent a) s y) :
    (stage T w N K).ready a D y := by
  refine ⟨⟨(stage_active r).shield h,?_,?_⟩,
    (h 20 (.inl (by decide))).trans r.2.1,(h 21 (.inl (by decide))).trans r.2.2⟩
  · intro i hi
    apply Eq.trans _ (r.1.frame i hi)
    rcases hi with hi|⟨hi,hk|hk⟩
    · exact h i (.inl (lt_of_lt_of_le hi (by decide : 20 ≤ 22)))
    · exact h i (.inr ⟨hi,.inl hk⟩)
    · exact h i (.inr ⟨hi,.inr ((monotone (data a) (by decide : 4 ≤ 8)).trans hk)⟩)
  · intro t ht
    apply (batch T w N K).producer.nearby (x:=parent a) (i:=t) (y:=s) (z:=y) (r.1.done t ht)
    intro k _
    have l := monotone (data a) (by decide : 4 ≤ 6)
    apply h
    have e : place 4 (parent a) ≤ (batch T w N K).col (parent a)
        + t.val*(batch T w N K).width (parent a)+k :=
      l.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
    exact .inr ⟨(lower (parent a) 4).trans e,.inr e⟩

end BOne.Main
