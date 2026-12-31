import RP.SF165.Rate.Graph.Double

/-! C18 quota (8). A public row can be used as a proxy even if the
non-bridge direction itself has no public full word. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {X E M : Type} [AddCommGroup M] [Module Bit M]
  [DecidableEq X] [DecidableEq E] [Fintype E] {G : Ends X E} {v : E → M}
  {h i j : E} {W : Submodule Bit M} {x a b : M}

def BridgeAt (v : E → M) (h : E) (x : M) := ∃ i,v i=x ∧ i ∈ spine v h
def OutsideAt (v : E → M) (h : E) (x : M) := ∃ i,v i=x ∧ v i ∉ whole v h
def Proxy (v : E → M) (h : E) (W : Submodule Bit M) (x : M) :=
  ∃ e,v e ∉ whole v h ∧ W.mkQ x=W.mkQ (v e)

def Actual (v : E → M) (x : M) := x=0 ∨ ∃ e,v e=x

def Kinds (v : E → M) (h : E) (W : Submodule Bit M) (x : M) :=
  x=0 ∨ x=v h ∨ FreeAt v h W x ∨ PaidAt v h W x ∨ BridgeAt v h x ∨ OutsideAt v h x

theorem Actual.kind (hx : Actual v x) (h : E) (W : Submodule Bit M) : Kinds v h W x := by
  rcases hx with hz|⟨i,rfl⟩
  · exact .inl hz
  by_cases he : i=h
  · exact .inr (.inl (congrArg v he))
  by_cases hb : Buddy v h i
  · by_cases hw : v i ∈ W
    · exact .inr (.inr (.inr (.inl ⟨i,rfl,hb,hw⟩)))
    exact .inr (.inr (.inl ⟨i,rfl,hb,hw⟩))
  by_cases hv : v i ∈ whole v h
  · exact .inr (.inr (.inr (.inr (.inl
      ⟨i,rfl,mem_filter.mpr ⟨mem_univ _,offwall he hb,hv⟩⟩))))
  exact .inr (.inr (.inr (.inr (.inr ⟨i,rfl,hv⟩))))

omit [DecidableEq E] [Fintype E] in
theorem PaidAt.inside (ha : PaidAt v h W a) : a ∈ W := by
  obtain ⟨i,rfl,_,hi⟩ := ha
  exact hi

theorem OutsideAt.proxy (ha : OutsideAt v h a) (hb : b ∈ W) (he : a+b=x) :
    Proxy v h W x := by
  obtain ⟨e,rfl,hi⟩ := ha
  have hz : W.mkQ b=0 := by rwa [mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨e,hi,by rw [← he,map_add,hz,add_zero]⟩

def Secondary (v : E → M) (h : E) (W : Submodule Bit M) (x a b : M) :=
  a=v h ∨ b=v h ∨ a=0 ∨ b=0 ∨ BridgeAt v h a ∨ BridgeAt v h b ∨
  FreeAt v h W a ∨ FreeAt v h W b ∨
  (OutsideAt v h a ∧ OutsideAt v h b) ∨
  (PaidAt v h W a ∧ OutsideAt v h b ∧ Proxy v h W x) ∨
  (OutsideAt v h a ∧ PaidAt v h W b ∧ Proxy v h W x)

theorem secondary (ha : Actual v a) (hb : Actual v b) (hx : x ∉ W)
    (he : a+b=x) (h : E) : Secondary v h W x a b := by
  unfold Secondary
  by_cases h₀ : a=v h
  · exact .inl h₀
  by_cases h₁ : b=v h
  · exact .inr (.inl h₁)
  apply Or.inr;apply Or.inr
  by_cases h₂ : a=0
  · exact .inl h₂
  by_cases h₃ : b=0
  · exact .inr (.inl h₃)
  apply Or.inr;apply Or.inr
  by_cases h₄ : BridgeAt v h a
  · exact .inl h₄
  by_cases h₅ : BridgeAt v h b
  · exact .inr (.inl h₅)
  apply Or.inr;apply Or.inr
  by_cases h₆ : FreeAt v h W a
  · exact .inl h₆
  by_cases h₇ : FreeAt v h W b
  · exact .inr (.inl h₇)
  apply Or.inr;apply Or.inr
  have ha' : PaidAt v h W a ∨ OutsideAt v h a := by
    rcases ha.kind h W with h'|h'|h'|h'|h'|h' <;> first | contradiction | exact .inl h' | exact .inr h'
  have hb' : PaidAt v h W b ∨ OutsideAt v h b := by
    rcases hb.kind h W with h'|h'|h'|h'|h'|h' <;> first | contradiction | exact .inl h' | exact .inr h'
  rcases ha' with h'|h' <;> rcases hb' with h''|h''
  · exact (hx (he ▸ W.add_mem h'.inside h''.inside)).elim
  · exact .inr (.inl ⟨h',h'',h''.proxy h'.inside ((add_comm ..).trans he)⟩)
  · exact .inr (.inr ⟨h',h'',h'.proxy h''.inside he⟩)
  exact .inl ⟨h',h''⟩

section Physical
variable {D I : Type} [DecidableEq D] {F A : Finset I} {s : I → Mask D}
  {R : Finset D} {r e f : I} {Y : Ends X ↥A} {k : ↥A}
  {L : Submodule Bit (Mask D)} {y : Mask D}

theorem View.secondary (q : View F s R r A Y k) (he : e ∈ F) (hf : f ∈ F)
    (hy : y ∉ L) (hs : clip R (s e)+clip R (s f)=y) :
    Secondary (labels R s A) k L y (clip R (s e)) (clip R (s f)) :=
  Graph.secondary (q.from_edge he) (q.from_edge hf) hy hs k

end Physical
end
end R65.Rate.Graph
