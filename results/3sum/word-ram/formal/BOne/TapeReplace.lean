import Word3.Dispatch
import Word3.LinkHostCall
import Word3.Subcall

/-! A subcall can use the finite input line and initially zeroed
working interval of a larger store. No instructions may see any
value beyond the original bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace BOne.Replay
open Word3 Word3.Ram
variable {m q I J x : Store} {r s d u : ℕ} {c : Code} {a : Instr}

def agrees (s : ℕ) (m q : Store) := ∀ i, i < s → m i = q i

theorem access (h : agrees s m q) (t : a.access s r m) : a.access s r q := by
  cases a <;> simp only [Instr.access] at *
  · exact t
  · exact t
  · exact ⟨t.1,t.2.1,by rw [←h _ t.2.1];exact t.2.2⟩
  · exact ⟨t.1,t.2.1,by rw [←h _ t.2.1];exact t.2.2⟩
  · exact ⟨t.1,t.2.1,by rw [←h _ t.1];exact t.2.2⟩
  · exact t

theorem cells (l : agrees r I J) (h : agrees s m q) (t : a.access s r m) :
    a.value I m = a.value J q ∧ a.dest m = a.dest q := by
  cases a <;> simp only [Instr.access,Instr.value,Instr.dest] at *
  · exact ⟨trivial,trivial⟩
  · exact ⟨h _ t.2,trivial⟩
  · rw [←h _ t.2.1]
    exact ⟨l _ t.2.2.2,trivial⟩
  · rw [←h _ t.2.1]
    exact ⟨h _ t.2.2.2,trivial⟩
  · exact ⟨h _ t.2.1,congrArg Int.toNat (h _ t.1)⟩
  · rw [h _ t.2.1,h _ t.2.2]
    exact ⟨rfl,trivial⟩

theorem replay (l : agrees r I J) (run : Run I r s d c m x u) (h : agrees s m q) :
    ∃ y, Run J r s d c q y u ∧ agrees s x y := by
  induction run generalizing q with
  | skip => exact ⟨_,.skip,h⟩
  | @atom m a t b =>
    obtain ⟨v,p⟩ := cells l h t
    refine ⟨_,.atom (access h t) (v ▸ b),?_⟩
    intro i hi
    simp only [Instr.step,Ram.set,v,p,h i hi]
  | seq _ _ m n =>
    obtain ⟨_,a,b⟩ := m h
    obtain ⟨_,e,f⟩ := n b
    exact ⟨_,a.seq e,f⟩
  | test hi _ j =>
    obtain ⟨y,e,t⟩ := j h
    rw [h _ hi] at e
    exact ⟨y,.test hi e,t⟩
  | stop hi e => exact ⟨_,.stop hi ((h _ hi).symm.trans e),h⟩
  | next hi e _ _ a b =>
    obtain ⟨_,g,u⟩ := a h
    obtain ⟨_,m,v⟩ := b u
    exact ⟨_,.next hi (by rw [←h _ hi];exact e) g m,v⟩

end BOne.Replay
