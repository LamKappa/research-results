import BOne.SolveSheets

/-! Exact downstream implication for the Word RAM theorem.
Only a rank estimate is assumed. No program, table, access lemma,
uniformity assertion or asymptotic cost is supplied by the premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 16384
set_option exponentiation.threshold 2100000
namespace BOne
open Word3 Seven BOne.Size OAI.LinearAlgebra.SpectralBooks

def RankInput : Prop :=
  ∀ κ : ℕ, 0 < κ →
    ∃ p : ℕ, ∃ _hp : Fact p.Prime, ∃ m : ℕ,
    ∃ T : Parameters κ p m flagSize truncation,
      asymptoticRank T.design.array < (Seven.Certificate.radix p m flagSize : ℝ)

def ByFormat : Prop :=
  ∀ κ p m : ℕ, ∀ [Fact p.Prime], ∀ T : Parameters κ p m flagSize truncation,
    T.design.Rectangular

def StrongThree : Prop :=
  ∀ κ w : ℕ, 0 < κ → ∃ (c : Ram.Code) (d C : ℕ),
    0 < d ∧ 0 < C ∧ Dispatch.Checked c κ w d C

theorem ByFormat.input (h : ByFormat) : RankInput := by
  intro κ hk
  obtain ⟨p,hp,g⟩ := Size.parameters κ hk
  obtain ⟨m,⟨T⟩⟩ := g.exists
  exact ⟨p,hp,m,T,T.design.strict_rank (h _ _ _ T)⟩

theorem RankInput.plan (h : RankInput) (κ : ℕ) (hk : 0 < κ) :
    ∃ p : ℕ, ∃ _hp : Fact p.Prime, ∃ m : ℕ,
      ∃ T : Parameters κ p m flagSize truncation, Nonempty (Size.Plan T) := by
  obtain ⟨p,hp,m,T,ht⟩ := h κ hk
  obtain ⟨q⟩ := T.design.obtain_tables T.group ht
  exact ⟨p,hp,m,T,⟨⟨q,T.design.exists_scorer.some⟩⟩⟩

theorem RankInput.devices (h : RankInput) (κ w : ℕ) (hk : 0 < κ) :
    Caller.Provides κ w := by
  obtain ⟨p,hp,m,T,⟨A⟩⟩ := h.plan κ hk
  exact ⟨p,hp,m,A.stride,A.rig,A.machines w⟩

theorem RankInput.checked (h : RankInput) : StrongThree := by
  intro κ w hk
  obtain ⟨p,hp,m,T,⟨A⟩⟩ := h.plan κ hk
  exact A.checked_program w

theorem StrongThree.meets (h : StrongThree) : ThreeList := by
  intro κ w hk
  obtain ⟨c,d,C,hd,hC,q⟩ := h κ w hk
  exact ⟨c,d,C,hd,hC,q.meets⟩

theorem RankInput.three (h : RankInput) : ThreeList := h.checked.meets

theorem RankInput.explicit (h : RankInput) (κ w : ℕ) (hk : 0 < κ) :
    ∃ (c : Ram.Code) (d C : ℕ) (A B : ℝ), 0 < d ∧ 0 < C ∧ 0 < A ∧ 0 < B ∧
      ∀ n (x : Instance), Admissible x n κ w →
        ∃ y s t, Completion c n d x y s t ∧ x.Rows y ∧
          limit n d ≤ 2^(((n+2).log2+1)*d) ∧
          total n s t^10000 ≤ C*(n+2)^18158 ∧ s^100000 ≤ C*(n+2)^162883 ∧
          total n s t^1000000 ≤ C*(n+2)^1815797 ∧ s^1000000 ≤ C*(n+2)^1628824 ∧
          (0 < n → (total n s t : ℝ) ≤ A*(n:ℝ)^((18158:ℝ)/10000) ∧
                    (s:ℝ) ≤ B*(n:ℝ)^((162883:ℝ)/100000)) := by
  obtain ⟨p,hp,m,k,T,⟨D⟩⟩ := h.devices κ w hk
  exact Caller.client D

end BOne
