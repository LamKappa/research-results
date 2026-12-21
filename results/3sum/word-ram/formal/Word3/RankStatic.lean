import Word3.RankTailPrice

/-! The scan skeleton specialization is independent of the input size,
the scores themselves, the menu indices, and the evaluator price functions.
Only the three actual instruction trees and constants p, k are used. -/

namespace Word3.Rank.ScanRam
open Word3.Ram

def literalTest (q g : ℕ) : Test Unit := ⟨q,g,0,fun _ => 0⟩
def plain (a b c : Code) : Stages :=
  ⟨⟨a,fun _ => 0⟩,⟨b,fun _ => 0⟩,⟨c,fun _ => 0⟩⟩

def highCode (p k : ℕ) (a b c : Code) : Code :=
  scan ⟨literalTest p 1,literalTest (p^k) p,literalTest (p^(2*k)) p⟩ (plain a b c)

def middleCode (p k : ℕ) (a b c : Code) : Code :=
  scan ⟨literalTest p 1,literalTest (p^k) p,literalTest (p^k) 1⟩ (plain a b c)

def tailCode (p k : ℕ) (a b c : Code) : Code :=
  scan ⟨literalTest p 1,literalTest p 1,literalTest (p^k) 1⟩ (plain a b c)

variable {A E : Type} [DecidableEq A] {p d h l ell : ℕ} [Fact p.Prime]

theorem high_static (D : Data A p d) (P : Plan p d h l) (k : ℕ) (T : Stages) :
    scan (D.highChecks P k) T = highCode p k T.a.code T.b.code T.c.code := rfl

theorem middle_static (D : Data A p d) (P : Plan p d h l) (k : ℕ) (T : Stages) :
    scan (D.middleChecks P k) T = middleCode p k T.a.code T.b.code T.c.code := rfl

theorem tail_static (D : Data A p d) (P : Plan p d h l) (S : Returns E p d ell)
    (k : ℕ) (T : Stages) :
    scan (D.tailChecks P S k) T = tailCode p k T.a.code T.b.code T.c.code := rfl

end Word3.Rank.ScanRam
