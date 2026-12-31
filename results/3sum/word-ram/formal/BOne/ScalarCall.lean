import Word3.Subcall
import Word3.RankMenuLayout

/-! Use the bounded register compiler for a two-argument operation.
Only O(1) control words are reserved. The inner machine is run at
its own word extent and then lifted by Run.more, so every live
array at and beyond the fence is protected. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace BOne.MenuCode
open Word3 Word3.Ram
variable {X : Type} {C : Context X} {f g S u : X → ℕ}

def args (S : X → ℕ) (h : ∀ x, 2 ≤ S x) (f g : X → ℕ) (a : ℕ) :
    Rank.Scalar.Context X where
  size := S
  two := h
  lo := a+2
  ready x m := m a = (f x:ℤ) ∧ m (a+1) = (g x:ℤ)
  move := by
    intro x m n r b
    exact ⟨(b _ (by omega)).trans r.1,(b _ (by omega)).trans r.2⟩

theorem scalar_call (hf : NatFast C f) (hg : NatFast C g) (hs : Tiny C.n S)
    (h : ∀ x, 2 ≤ S x)
    (comp : ∀ a, Rank.Scalar.Calc (args S h f g a) u) :
    NatFast C u := by
  constructor
  · have b : Bound C.n u :=
      (hs.bound.pow (comp 0).word).of_le (comp 0).bound
    simpa only [Int.natAbs_natCast] using b
  intro a ha
  obtain ⟨p⟩ := Ram.Fast.program hf a ha
  obtain ⟨q⟩ := Ram.Fast.program hg (a+1) (by omega)
  let r := (comp a).build (a+2) le_rfl
  let top := p.finish+q.finish+(a+2+r.span+1)
  have u₁ : p.finish ≤ top := by unfold top;omega
  have u₂ : q.finish ≤ top := by unfold top;omega
  have u₃ : a+2+r.span ≤ top := by unfold top;omega
  have z : a+2 < top := by unfold top;omega
  obtain ⟨e,he⟩ := hs.pow r.exp
  obtain ⟨k,hk⟩ := hs.bound.pow r.exp
  refine ⟨.seq p.code (.seq q.code (.seq r.code (.atom (.copy a (a+2))))),top,by omega,
    p.clock+q.clock+1+e+1+19+1,p.word+q.word+k,?_⟩
  intro x D m init
  obtain ⟨v,t₁,p₁,c₁,l₁,m₁⟩ := p.run (init.weaken u₁ (by omega))
  have j := init.after p₁ l₁ ha u₁
  obtain ⟨y,t₂,p₂,c₂,l₂,m₂⟩ := q.run (j.weaken u₂ (by omega))
  have ok : (args S h f g a).ready x y :=
    ⟨(l₂ a (.inl (Nat.lt_succ_self _))).trans m₁,m₂⟩
  obtain ⟨w,t₃,p₃,c₃,l₃,m₃⟩ := r.run x y D.input D.length top D.limit ok u₃
    ((hk x).trans (init.width (by omega)))
  have bigger := p₃.more (init.room.trans init.cells)
  have legal := bigger.safe (p₂.safe (p₁.safe init.valid))
  have h₄ : Run D.input D.length D.words D.limit (.atom (.copy a (a+2))) w
      (set w a (w (a+2))) 16 :=
    .atom ⟨init.addr (by omega),init.addr z⟩ (legal _)
  have l : Keep y w a top := by
    intro i h
    rcases h with h|h
    · exact l₃ _ (by omega)
    · exact p₃.outside h
  refine ⟨_,_,.seq p₁ (.seq p₂ (.seq bigger h₄)),?_,?_,(set_same ..).trans m₃⟩
  · have a₁ := plus_bound (bits_two (C.n x)) c₁ c₂
    have a₂ := plus_bound (bits_two (C.n x)) a₁ (c₃.trans (he x))
    rw [show t₁+(t₂+(t₃+16+1)+1)+1 = t₁+t₂+t₃+19 by omega]
    exact plus_bound (a:=p.clock+q.clock+1+e+1) (d:=19) (bits_two (C.n x)) a₂
      (fixed (bits_two (C.n x)) 19)
  · exact (((l₁.expand le_rfl u₁).trans (l₂.expand (by omega) u₂)).trans l).trans
      (Keep.store _ _ le_rfl (by omega))

end BOne.MenuCode
