import RP.SF167.MixedRules

namespace R67.Price
noncomputable section
inductive Table
  | leaf (c : Cell)
  | price (x : ℚ) (left right : Table)
  | fraction (x : ℚ) (left right : Table)

def Table.lookup (s f : ℚ) : Table → Cell
  | .leaf c => c
  | .price x l h => if s ≤ x then l.lookup s f else h.lookup s f
  | .fraction x l h => if f ≤ x then l.lookup s f else h.lookup s f

def Table.verify : Table → Box → Bool
  | .leaf c, W => check W c
  | .price x l h, W => l.verify {W with high:=x} && h.verify {W with low:=x}
  | .fraction x l h, W => l.verify {W with f1:=x} && h.verify {W with f0:=x}

theorem Table.enclosure {T : Table} {W : Box} {s f : ℚ} (hv : T.verify W = true)
    (hi : W.In s f) :
    ∃ U : Box, U.In s f ∧ U.kind = W.kind ∧ check U (T.lookup s f) = true := by
  induction T generalizing W with
  | leaf c => exact ⟨_,hi,rfl,hv⟩
  | price x l h ih hl =>
    rw [verify,Bool.and_eq_true] at hv
    rw [lookup]
    split
    next he => exact ih (W:={W with high:=x}) hv.1 ⟨hi.1,he,hi.2.2⟩
    next he => exact hl (W:={W with low:=x}) hv.2 ⟨(lt_of_not_ge he).le,hi.2⟩
  | fraction x l h ih hl =>
    rw [verify,Bool.and_eq_true] at hv
    rw [lookup]
    split
    next he => exact ih (W:={W with f1:=x}) hv.1 ⟨hi.1,hi.2.1,hi.2.2.1,he⟩
    next he => exact hl (W:={W with f0:=x}) hv.2 ⟨hi.1,hi.2.1,(lt_of_not_ge he).le,hi.2.2.2⟩

structure Checked (W : Box) where
  tree : Table
  valid : tree.verify W = true

def byPrice {W : Box} (x : ℚ) (l : Checked {W with high:=x})
    (h : Checked {W with low:=x}) : Checked W :=
  ⟨.price x l.tree h.tree, by rw [Table.verify,l.valid,h.valid];rfl⟩

def byFraction {W : Box} (x : ℚ) (l : Checked {W with f1:=x})
    (h : Checked {W with f0:=x}) : Checked W :=
  ⟨.fraction x l.tree h.tree, by rw [Table.verify,l.valid,h.valid];rfl⟩

end
end R67.Price
