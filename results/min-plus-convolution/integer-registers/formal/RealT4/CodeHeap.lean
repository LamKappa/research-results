import RealT4.GateHeap

namespace RealT4.Machine

variable {M t n m : ℕ} {d a b z y x : Data}

theorem Live.retain (u : Live M a b n) (v : Live M a d m) (h : n+m ≤ t) :
    Live M a d t := by
  intro H s w
  obtain ⟨J,e,sj,_⟩ := u H s w
  exact (v J sj (w.ext e)).prev e h

theorem Live.bind (p : Live M a b n) (q : Live M (.pair a b) d m) (h : n+m+1 ≤ t) :
    Live M a d t :=
  ((Live.id M a).pair p).seq q (by omega)

theorem Live.scanStep (p : Live M (.pair x (.pair a y)) z n)
    (q : Live M (.pair x (.pair b z)) d m) (h : n+m+5 ≤ t) :
    Live M (.pair x (.pair (.pair a b) y)) d t := by
  intro H s u
  obtain ⟨_,e₁,s₁,a₁⟩ := newPair s u.right.left.left u.right.right
  obtain ⟨_,e₂,s₂,a₂⟩ := newPair s₁ (u.left.ext e₁) a₁
  have e := e₁.join e₂ le_rfl
  obtain ⟨_,e₃,s₃,a₃⟩ := p _ s₂ a₂
  have e' := e.join e₃ le_rfl
  obtain ⟨_,e₄,s₄,a₄⟩ := newPair s₃ (u.right.left.right.ext e') a₃
  have e'' := e'.join e₄ le_rfl
  obtain ⟨_,e₅,s₅,a₅⟩ := newPair s₄ (u.left.ext e'') a₄
  exact (q _ s₅ a₅).prev (e''.join e₅ le_rfl) (by omega)

theorem Live.loop {v : ℕ → Data} {b : ℕ → ℕ} {k : ℕ}
    (hk : k ≤ M) (init : Live M x (v 0) t)
    (step : ∀ i < k, Live M (.pair x (.pair (.nat i) (v i))) (v (i+1)) (b i)) :
    Live M x (v k) (t + ∑ i ∈ Finset.range k, (b i + 3)) := by
  suffices ∀ j ≤ k, Live M x (v j) (t + ∑ i ∈ Finset.range j, (b i+3)) from this _ le_rfl
  intro j hj
  induction j with
  | zero => simpa
  | succ j ih =>
    have hj' : j < k := hj
    have num : Live M x (.nat j) 1 := fun _ s _ => newNat s (hj'.le.trans hk)
    rw [Finset.sum_range_succ]
    exact ((Live.id M x).pair (num.pair (ih hj'.le))).seq (step j hj') (by omega)

/-- The storage charge is the budget in the execution judgement, on top of the
input. In particular, fan-out only reuses pointers. -/
theorem Runs.store [Fmt X] [Fmt Y] {p : Code X Y} {x : X} {y : Y} (run : Runs M p x y t) :
    Live M (pack x) (pack y) t := by
  induction run with
  | gate he hs ht => rw [← he]; exact (Gate.store _ _ hs).relax ht
  | bind _ _ ht hp hq => exact hp.bind hq ht
  | seq _ _ ht hp hq => exact hp.seq hq (by omega)
  | branch hs _ ht hp => exact (Gate.store _ _ hs).retain hp (by omega)
  | scanNil ht => exact fun _ s u => More.already s u.right.right _
  | scanCons _ _ ht hp hq => exact Live.scanStep hp hq ht
  | @loop A B _ _ n s body r k t v b _ hk hv hn hs _ ht ih =>
    have ini : Live M (pack r) (pack (v 0)) s.size := hv ▸ s.store r hs
    have hold := Live.loop (v:=fun j => pack (v j)) (b:=b) hk ini ih
    exact (n.store r hn).retain hold (by omega)

def InputOK [Fmt X] (M : ℕ) (x : X) : Prop := (pack x).small M
def cells [Fmt X] (x : X) : ℕ := (pack x).cells

/-- Word and pointer audit for a run. The externally chosen bit width must cover
both the scalar bound M and the exact number of input and newly allocated cells. -/
theorem Runs.storage_bound [Fmt X] [Fmt Y] {p : Code X Y} {x : X} {y : Y}
    (proof : Runs M p x y t) (h : InputOK M x) :
    run p x = y ∧ InputOK M y ∧
    ∃ I J : Heap, I.next ≤ cells x ∧ Ext I J t ∧ Sound M I ∧ Sound M J ∧
      Has I (pack x) ∧ Has J (pack y) ∧ J.next ≤ cells x+t := by
  have h₀ : Sound M Heap.empty := by intro p hp; exact (Nat.not_lt_zero p hp).elim
  obtain ⟨I,hI,sI,ix⟩ := store_input h₀ h
  obtain ⟨J,hJ,sJ,jy⟩ := proof.store _ sI ix
  have e : I.next ≤ cells x := by simpa [Heap.empty,cells] using hI.2.1
  exact ⟨proof.exact,jy.small sJ,I,J,e,hJ,sI,sJ,ix,jy,
    hJ.2.1.trans (Nat.add_le_add_right e _)⟩

end RealT4.Machine
