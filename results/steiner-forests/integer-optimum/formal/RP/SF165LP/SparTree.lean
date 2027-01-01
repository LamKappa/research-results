import RP.SF165LP.SparParts

/-! The same public tree and the same slot names, with the support
written on distinct blocks. Constants below depend only on the horizon. -/
namespace R65.Journal.Spar
noncomputable section
open R67 R67.Matrix Finset
open scoped Classical

def multiplier : ℕ → ℕ
  | 0 => 16
  | n+1 => 30 + Fintype.card Sale.Slot * (7 + multiplier n)

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] [QCode V] [QCode E] [QCode D]
  (g : Net V E D) (a : Front E D) (av : Finset E → ℚ) (es : List E)

def blockTree : ℕ → Finset E → Rows (Key E D)
  | 0,P => supportRows g P
  | n+1,P =>
      supportRows g P ++ (if g.serves P then [] else
        (caps g es P ++ charges g a av es P) ++
          each univ (fun t : Sale.Slot => across g a es P t ++
            renamed (emb t) (blockTree n (nextP g a es P t))))

def blockMatrix (n : ℕ) : Problem E D :=
  ⟨total g R67.Matrix.Id.original, root E D ++ (supportRows g ∅ ++
    (if g.possible then
      edgeGate E D (.child zeroCode) ++ renamed (.child zeroCode) (blockTree g a av es n g.free)
     else []))⟩

theorem real_blockTree (n : ℕ) (P : Finset E) (z : Key E D → ℝ) :
    RealHolds (blockTree g a av es n P) z ↔ RealHolds (tree g a av es n P) z := by
  induction n generalizing P z with
  | zero => exact real_support g P z
  | succ n ih =>
    rw [blockTree,tree,real_both,real_both,real_support]
    split
    · rfl
    simp only [real_both,real_each,real_renamed,ih]

theorem real_blockMatrix (n : ℕ) (z : Key E D → ℝ) :
    RealHolds (blockMatrix g a av es n).rows z ↔ RealHolds (matrix g a av es n).rows z := by
  dsimp only [blockMatrix,matrix]
  split <;> simp only [real_both,real_support,real_renamed,real_blockTree]

theorem size_blockTree (n : ℕ) (P : Finset E) :
    size (blockTree g a av es n P) ≤ multiplier n * scale V E D := by
  induction n generalizing P with
  | zero => exact size_support_scale g P
  | succ n ih =>
    rw [blockTree,size_append,multiplier,Nat.add_mul]
    have hs := size_support_scale g P
    have hs' : 16 * scale V E D ≤ 30 * scale V E D := Nat.mul_le_mul_right _ (by decide)
    split
    · rw [size_nil,Nat.add_zero]
      exact (hs.trans hs').trans (Nat.le_add_right _ _)
    rw [size_append,← Nat.add_assoc]
    apply Nat.add_le_add
    · exact (Nat.add_le_add hs (size_local g a av es P)).trans_eq
        (by rw [← Nat.add_mul])
    rw [Nat.mul_assoc,← card_univ (α:=Sale.Slot)]
    apply size_each_le
    intro t _
    rw [size_append,size_rename,Nat.add_mul]
    exact Nat.add_le_add (size_across_scale g a es P t) (ih _)

theorem size_blockMatrix (n : ℕ) :
    size (blockMatrix g a av es n).rows + (blockMatrix g a av es n).minimize.terms.length ≤
      (25 + multiplier n) * scale V E D := by
  have hh : size (if g.possible then
      edgeGate E D (.child zeroCode) ++ renamed (.child zeroCode) (blockTree g a av es n g.free)
      else []) ≤ 3 * scale V E D + multiplier n * scale V E D := by
    split
    · rw [size_append,size_rename]
      apply Nat.add_le_add _ (size_blockTree g a av es n g.free)
      refine (size_edgeGate _).trans ?_
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (scale_ge (V:=V) (E:=E) (D:=D)).2.1
    · exact Nat.zero_le _
  have hr := size_root (E:=E) (D:=D)
  have ht := size_support_scale g ∅
  have hm := (scale_ge (V:=V) (E:=E) (D:=D)).2.1
  dsimp only [blockMatrix]
  rw [size_append,size_append,Nat.add_mul]
  simp only [total,Form.sum,List.length_map,length_serial,card_univ]
  omega

end
end R65.Journal.Spar
