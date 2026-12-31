import RP.SF167.Records
/-! Real double crossings, independently of which direction or class is
ultimately redeemed. Each late true component has a single final word. -/
namespace R67.Net
open Finset Submodule
noncomputable section
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T : Finset R} {a b : R → E} {m : R → ℚ}
    {τ : Finset V → ℚ} {lead : Finset V → Mask D}

/-- m is 1 or 2 on recorded late occurrences. The implication for a
component past its date does not require that it is currently marked. -/
structure LateCross (g : Net V E D) (P F : Finset E) (s : E → Mask D)
    (Z : R → Stamp V) (T : Finset R) (a b : R → E) (m : R → ℚ)
    (τ : Finset V → ℚ) (lead : Finset V → Mask D) : Prop where
  left : ∀ j ∈ T, a j ∈ F ∧ g.jump (Z j).cut (a j) ≠ 0
  right : ∀ j ∈ T, b j ∈ F ∧ g.jump (Z j).cut (b j) ≠ 0
  distinct : ∀ j ∈ T, g.owner P F (a j) ≠ g.owner P F (b j)
  change : ∀ j ∈ T, ∀ i, (i=a j ∨ i=b j) → τ (g.owner P F i) ≤ (Z j).start →
    s i = lead (g.owner P F i)
  post : ∀ j ∈ T, τ (g.owner P F (a j)) ≤ (Z j).start ∨
    τ (g.owner P F (b j)) ≤ (Z j).start
  both : ∀ j ∈ T, 1 < m j → τ (g.owner P F (a j)) ≤ (Z j).start ∧
    τ (g.owner P F (b j)) ≤ (Z j).start
  cap : ∀ j ∈ T, m j ≤ 2
  letter : ∀ j ∈ T, s (a j) + s (b j) = g.sig (Z j).cut

def markedReps (g : Net V E D) (P F G : Finset E) (s : E → Mask D)
    (lead : Finset V → Mask D) :=
  (reps F (shortRow s G)).filter (fun e => shortRow s G e =
      (rows s G).mkQ (lead (g.owner P F e)))

def livePairs (T : Finset R) (a b : R → E) (G : Finset E) (s : E → Mask D) :=
  T.filter fun j => shortRow s G (a j) ≠ 0 ∧ shortRow s G (b j) ≠ 0

def low (g : Net V E D) (F G : Finset E) (s : E → Mask D) (a b : R → E) (j : R) :=
  if g.classPrice F G s (a j) ≤ g.classPrice F G s (b j) then a j else b j

def high (g : Net V E D) (F G : Finset E) (s : E → Mask D) (a b : R → E) (j : R) :=
  if g.classPrice F G s (a j) ≤ g.classPrice F G s (b j) then b j else a j

def lowRep (g : Net V E D) (F G : Finset E) (s : E → Mask D) (a b : R → E) :=
  reprOf F (shortRow s G) ∘ g.low F G s a b
def highRep (g : Net V E D) (F G : Finset E) (s : E → Mask D) (a b : R → E) :=
  reprOf F (shortRow s G) ∘ g.high F G s a b

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem order_choices (g : Net V E D) (F G : Finset E) (s : E → Mask D) (a b : R → E)
    (j : R) :
    (g.low F G s a b j = a j ∧ g.high F G s a b j = b j) ∨
    (g.low F G s a b j = b j ∧ g.high F G s a b j = a j) := by
  unfold low high
  split <;> simp

omit [DecidableEq V] in
theorem marked_unique (g : Net V E D) (P F G : Finset E) (s : E → Mask D)
    (lead : Finset V → Mask D) :
    Set.InjOn (g.owner P F) (g.markedReps P F G s lead) := by
  intro i hi j hj eq
  obtain ⟨h1,h2⟩ := mem_filter.mp hi
  obtain ⟨h3,h4⟩ := mem_filter.mp hj
  exact reps_inj F (shortRow s G) h1 h3 (h2.trans ((congrArg _ (congrArg lead eq)).trans h4.symm))

namespace LateCross
variable (c : g.LateCross P F s Z T a b m τ lead)
include c

omit [DecidableEq V] in
theorem mono (ht : A ⊆ T) : g.LateCross P F s Z A a b m τ lead :=
  ⟨fun _ hj => c.left _ (ht hj),fun _ hj => c.right _ (ht hj),
   fun _ hj => c.distinct _ (ht hj),fun _ hj => c.change _ (ht hj),
   fun _ hj => c.post _ (ht hj),fun _ hj => c.both _ (ht hj),
   fun _ hj => c.cap _ (ht hj),fun _ hj => c.letter _ (ht hj)⟩

omit [DecidableEq V] in
theorem pair_facts {j : R} (hj : j ∈ livePairs T a b G s) :
    (g.low F G s a b j ∈ F ∧ g.jump (Z j).cut (g.low F G s a b j) ≠ 0 ∧
       shortRow s G (g.low F G s a b j) ≠ 0) ∧
    (g.high F G s a b j ∈ F ∧ g.jump (Z j).cut (g.high F G s a b j) ≠ 0 ∧
       shortRow s G (g.high F G s a b j) ≠ 0) := by
  obtain ⟨ht,h1,h2⟩ := mem_filter.mp hj
  obtain ⟨ha,hc⟩ := c.left _ ht
  obtain ⟨hb,hd⟩ := c.right _ ht
  rcases g.order_choices F G s a b j with ⟨e1,e2⟩|⟨e1,e2⟩ <;>
    rw [e1,e2] <;> tauto

omit [DecidableEq V] in
theorem flags (h : g.Minimal P F) (hr : g.Routing P F s) (hg : G ⊆ F)
    {j : R} (hj : j ∈ livePairs T a b G s) {x : E} (hx : x=a j ∨ x=b j)
    (hx' : x ∈ F) (hn : shortRow s G x ≠ 0) :
    let i := reprOf F (shortRow s G) x
    g.owner P F i = g.owner P F x ∧ i ∈ reps F (shortRow s G) ∧
    (τ (g.owner P F i) ≤ (Z j).start → i ∈ g.markedReps P F G s lead) := by
  intro i
  have eq : shortRow s G i = shortRow s G x := (repr_spec _ hx').2
  have hown := (g.owner_preserved h hr hg hx' (repr_spec _ hx').1 hn eq.symm).symm
  have hm : i ∈ reps F (shortRow s G) := repr_mem hx' hn
  refine ⟨hown,hm,?_⟩
  intro hl
  rw [hown] at hl
  apply mem_filter.mpr
  refine ⟨hm,?_⟩
  rw [eq,hown]
  exact congrArg (rows s G).mkQ (c.change _ (mem_filter.mp hj).1 x hx hl)


omit [DecidableEq V] in
theorem active_pair (h : g.Minimal P F) (hr : g.Routing P F s) (hg : G ⊆ F)
    {j : R} (hj : j ∈ livePairs T a b G s) :
    let x := g.lowRep F G s a b j
    let y := g.highRep F G s a b j
    let M := g.markedReps P F G s lead
    let t := (Z j).start
    x ∈ reps F (shortRow s G) ∧ y ∈ reps F (shortRow s G) ∧
    g.owner P F x ≠ g.owner P F y ∧
    (τ (g.owner P F x) ≤ t → x ∈ M) ∧ (τ (g.owner P F y) ≤ t → y ∈ M) ∧
    (τ (g.owner P F x) ≤ t ∨ τ (g.owner P F y) ≤ t) ∧
    (1 < m j → x ∈ M ∧ y ∈ M) := by
  intro x y M t
  obtain ⟨hf,hf'⟩ := c.pair_facts hj
  have ho := g.order_choices F G s a b j
  obtain ⟨hx,hxm,hx1⟩ := c.flags h hr hg hj (x:=g.low F G s a b j)
    (by tauto) hf.1 hf.2.2
  obtain ⟨hy,hym,hy1⟩ := c.flags h hr hg hj (x:=g.high F G s a b j)
    (by tauto) hf'.1 hf'.2.2
  have hj' := (mem_filter.mp hj).1
  refine ⟨hxm,hym,?_,hx1,hy1,?_,?_⟩
  · change g.owner P F (reprOf F _ _) ≠ g.owner P F (reprOf F _ _)
    rw [hx,hy]
    rcases ho with ⟨h0,h1⟩|⟨h0,h1⟩ <;> rw [h0,h1]
    · exact c.distinct _ hj'
    · exact (c.distinct _ hj').symm
  · have hpost := c.post j hj'
    change τ (g.owner P F (reprOf F _ _)) ≤ t ∨ τ (g.owner P F (reprOf F _ _)) ≤ t
    rw [hx,hy]
    rcases ho with ⟨h0,h1⟩|⟨h0,h1⟩ <;> rw [h0,h1]
    · exact hpost
    · exact hpost.symm
  · intro hm
    have hb := c.both j hj' hm
    refine ⟨hx1 ?_,hy1 ?_⟩
    · rw [hx]
      rcases ho with ⟨h0,_⟩|⟨h0,_⟩ <;> rw [h0]
      · exact hb.1
      · exact hb.2
    · rw [hy]
      rcases ho with ⟨_,h0⟩|⟨_,h0⟩ <;> rw [h0]
      · exact hb.2
      · exact hb.1

omit [DecidableEq V] in
theorem traced (h : g.Minimal P F) (hr : g.Routing P F s) (hg : G ⊆ F) :
    g.Traces P F G (reps F (shortRow s G)) s (livePairs T a b G s)
      (g.lowRep F G s a b) (g.highRep F G s a b)
      (g.markedReps P F G s lead) (τ ∘ g.owner P F) := by
  refine ⟨hg,reps_subset _ _,reps_out _ _ _,fun _ h' => reps_nonzero h',
    reps_inj _ _,g.marked_unique _ _ _ _ _,?_,?_,?_,?_⟩
  · intro j hj
    obtain ⟨x,y,_⟩ := c.active_pair h hr hg hj
    exact ⟨x,y⟩
  · exact fun j hj => (c.active_pair h hr hg hj).2.2.1
  · intro j hj
    obtain ⟨_,_,_,hx,hy,hp,_⟩ := c.active_pair h hr hg hj
    exact hp.imp hx hy
  · intro j hj i k he _ hk l _ heq
    obtain ⟨_,_,_,hx,hy,hp,_⟩ := c.active_pair h hr hg hj
    simp only [Function.comp_apply, ← heq]
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have ht := lt_of_not_ge (mt hy hk)
      exact lt_of_le_of_lt (hp.resolve_right (mt hy hk)) ht
    · have ht := lt_of_not_ge (mt hx hk)
      exact lt_of_le_of_lt (hp.resolve_left (mt hx hk)) ht
end LateCross
end
end R67.Net
