import OBP.Basic
import OBP.Phase

/-! Simulation on actual inputs. Every old bin has a witness excluding any
further use in the gap. -/
namespace OBP
structure Gap (A : Online) (xs : List Item) (l u : ℝ) : Prop where
  valid : Valid xs
  nonneg : 0 ≤ l
  lt : l < u
  past : ∀ x ∈ xs, x.a ≤ l
  dead : ∀ b ∈ A.run xs, ∃ y ∈ b, y.d ≤ l

private theorem localStep {x : Item} {bs old out : List Bin}
    (h : Step x (bs ++ old) out) (no : ∀ b ∈ old, ¬Can b x) :
    ∃ cs, out = cs ++ old ∧ Step x bs cs := by
  generalize he : bs ++ old = input at h
  cases h with
  | fresh =>
    rw [← he]
    exact ⟨_, rfl, Step.fresh _⟩
  | reuse p b q hc =>
    rcases List.append_eq_append_iff.mp he with ⟨r, _, ho⟩|⟨r, hb, hr⟩
    · exact (no b (by rw [ho]; simp) hc).elim
    cases r with
    | nil => exact (no b (by rw [← List.nil_append old, ← hr]; simp) hc).elim
    | cons c s =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj hr
      rw [hb]
      exact ⟨_, by simp, Step.reuse p b s hc⟩

variable {A : Online} {xs : List Item} {l u : ℝ}

theorem Gap.extend (g : Gap A xs l u) {x : Item} (ht : l < x.a)
    {bs out : List Bin} (h : Step x (bs ++ A.run xs) out) :
    ∃ cs, out = cs ++ A.run xs ∧ Step x bs cs := by
  apply localStep h
  intro b hb hc
  obtain ⟨y, hy, hd⟩ := g.dead b hb
  linarith [hc.2 y hy]

/-- The arrival cursor a stays strictly below the common early dispatch
time t. The interval (i,j) shrinks only after the algorithm responds. -/
def Live (A : Online) (xs : List Item) (l u : ℝ)
    (L : List ℝ) (E O : Multiset ℝ) : Prop :=
  ∃ (ys : List Item) (bs : List Bin) (e o : Bin) (a t i j : ℝ),
    Valid ys ∧ (∀ x ∈ ys, x.a ≤ a) ∧ l ≤ a ∧ a < t ∧ t ≤ i ∧ i < j ∧ j ≤ u ∧
    A.run ys = bs ++ A.run xs ∧ L = bs.map vol ∧ bs.length = E.card ∧
    (ys : Bin) = (xs : Bin) + e + o ∧ e.map Item.s = E ∧ o.map Item.s = O ∧
    Covers e t ∧ (∀ x ∈ o, x.a ≤ t ∧ j ≤ x.d) ∧
    ∀ b ∈ bs, ∃ y ∈ b, y.d ≤ i

theorem Gap.start (g : Gap A xs l u) : Live A xs l u [] 0 0 := by
  refine ⟨xs, [], 0, 0, l, (l+u)/2, (l+u)/2, u, g.valid, g.past, le_rfl,
    by linarith [g.lt], le_rfl, by linarith [g.lt], le_rfl, ?_⟩
  simp [Covers]

theorem Gap.finish (g : Gap A xs l u) {L E O} (h : Live A xs l u L E O) :
    ∃ (ys : List Item) (e o : Bin) (t i j : ℝ), Gap A ys i j ∧
    l ≤ t ∧ t ≤ i ∧ j ≤ u ∧ cost A ys = cost A xs + E.card ∧
    (ys : Bin) = (xs : Bin) + e + o ∧ e.map Item.s = E ∧ o.map Item.s = O ∧
    Covers e t ∧ (∀ x ∈ o, x.a ≤ t ∧ j ≤ x.d) := by
  obtain ⟨ys, bs, e, o, a, t, i, j, hv, ha, hl, h1, h2, h3, h4, hb, _, hn, hy,
    he, ho, hte, hto, hd⟩ := h
  refine ⟨ys,e,o,t,i,j,⟨hv,by linarith [g.nonneg],h3,?_,?_⟩,by linarith,h2,h4,?_,
    hy,he,ho,hte,hto⟩
  · intro x hx; linarith [ha x hx]
  · rw [hb, List.forall_mem_append]
    refine ⟨hd, ?_⟩
    intro b hm
    obtain ⟨y,hy',hdy⟩ := g.dead b hm
    exact ⟨y,hy',by linarith⟩
  · simp [cost, hb, hn, Nat.add_comm]

theorem Gap.moves (g : Gap A xs l u) : ExtendsPhase (Live A xs l u) := by
  rintro L E O ⟨ys, bs, e, o, a, t, i, j, hv, ha, hl, h1, h2, h3, h4, hb, rfl,
    hn, hy, he, ho, hte, hto, hd⟩ s hs hsu
  let x : Item := ⟨(a+t)/2,(i+j)/2,s⟩
  have ax : a < x.a := by dsimp [x]; linarith
  have tx : x.a < t := by dsimp [x]; linarith
  have ix : i < x.d := by dsimp [x]; linarith
  have jx : x.d < j := by dsimp [x]; linarith
  have past : ∀ y ∈ ys, y.a ≤ x.a := fun y h => le_trans (ha y h) ax.le
  have valid : Valid (x :: ys) :=
    ⟨hv, past, by linarith, hs, hsu⟩
  have newPast : ∀ y ∈ x :: ys, y.a ≤ x.a := by simpa using past
  have hstep := A.step x ys valid
  rw [hb] at hstep
  obtain ⟨cs, hcs, hst⟩ := g.extend (show l < x.a by linarith) hstep
  cases hst with
  | fresh =>
    left
    refine ⟨x :: ys, {x} :: bs, x ::ₘ e, o, x.a, t, x.d, j, valid, newPast, by linarith,
      tx, by linarith, jx, h4, hcs, ?_, ?_, ?_, ?_, ho, ?_, hto, ?_⟩
    · simp [x]
    · simp [hn]
    · change x ::ₘ (ys : Bin) = _
      simp [hy]
    · simp [he, x]
    · intro y hm
      rcases Multiset.mem_cons.mp hm with rfl|hm
      · exact ⟨tx.le, by linarith⟩
      · exact hte y hm
    · intro b hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact ⟨x, by simp, le_rfl⟩
      · obtain ⟨y,hm',hdy⟩ := hd b hm
        exact ⟨y,hm',le_trans hdy ix.le⟩
  | reuse p b r hc =>
    right
    refine ⟨p.map vol, vol b, r.map vol, by simp, hc.1, x :: ys,
      p ++ (x ::ₘ b) :: r, e, x ::ₘ o, x.a, t, i, x.d, valid, newPast, by linarith,
      tx, h2, ix, by linarith, hcs, ?_, ?_, ?_, he, ?_, hte, ?_, ?_⟩
    · simp [x, add_comm]
    · simpa using hn
    · change x ::ₘ (ys : Bin) = _
      simp [hy]
    · simp [ho, x]
    · intro y hm
      rcases Multiset.mem_cons.mp hm with rfl|hm
      · exact ⟨tx.le, le_rfl⟩
      · exact ⟨(hto y hm).1, le_trans jx.le (hto y hm).2⟩
    · simp only [List.forall_mem_append, List.forall_mem_cons] at hd ⊢
      obtain ⟨y,hym,hdy⟩ := hd.2.1
      exact ⟨hd.1, ⟨y, Multiset.mem_cons_of_mem hym, hdy⟩, hd.2.2⟩
end OBP
