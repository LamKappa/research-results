import EF.Rule

namespace OBP.EF

/-- Presence in the cut after arrivals and before dispatches. -/
def Here (b : Bin) (t : ℝ) : Prop :=
  (∃ y ∈ b, y.a ≤ t) ∧ ∀ y ∈ b, t ≤ y.d

def Meet (b c : Bin) : Prop :=
  ∀ t, Here b t → Here c t → 1 < vol b + vol c

def Early (b : Bin) (D : ℝ) : Prop := ∃ y ∈ b, y.d ≤ D

def Miss (b c : Bin) (D : ℝ) : Prop :=
  ∃ x ∈ c, x.d ≤ D ∧ (∃ y ∈ b, y.a ≤ x.a) ∧ ¬Can b x

def Pair (b c : Bin) : Prop := Meet b c ∧
  ∀ D, Early b D → Early c D → Miss b c D ∨ Miss c b D

theorem Pair.symm {b c : Bin} (h : Pair b c) : Pair c b :=
  ⟨fun t hc hb => by rw [add_comm]; exact h.1 t hb hc, fun D hc hb => (h.2 D hb hc).symm⟩

theorem Meet.symm {b c : Bin} (h : Meet b c) : Meet c b :=
  fun t hc hb => by rw [add_comm]; exact h t hb hc

theorem Here.old {b : Bin} {x : Item} {t : ℝ} (h : Here (x ::ₘ b) t)
    (hx : ∃ y ∈ b, y.a ≤ x.a) : Here b t := by
  refine ⟨?_,fun y hy => h.2 y (Multiset.mem_cons_of_mem hy)⟩
  obtain ⟨z,hz,hzt⟩ := h.1
  rcases Multiset.mem_cons.mp hz with rfl|hz
  · obtain ⟨y,hy,ha⟩ := hx
    exact ⟨y,hy,ha.trans hzt⟩
  exact ⟨z,hz,hzt⟩

theorem Miss.growLeft {b c : Bin} {D : ℝ} (h : Miss b c D)
    {x : Item} (hx : 0 < x.s) : Miss (x ::ₘ b) c D := by
  obtain ⟨z,hz,hd,⟨y,hy,ha⟩,hn⟩ := h
  refine ⟨z,hz,hd,⟨y,Multiset.mem_cons_of_mem hy,ha⟩,?_⟩
  intro hc
  apply hn
  obtain ⟨hv,ht⟩ := hc
  rw [vol_cons] at hv
  exact ⟨by linarith, fun a ha' => ht a (Multiset.mem_cons_of_mem ha')⟩

theorem Miss.growRight {b c : Bin} {D : ℝ} (h : Miss b c D)
    (x : Item) : Miss b (x ::ₘ c) D := by
  obtain ⟨z,hz,hd,hw⟩ := h
  exact ⟨z,Multiset.mem_cons_of_mem hz,hd,hw⟩

theorem Pair.grow {b c : Bin} {x : Item} (h : Pair b c)
    (hx : 0 < x.s) (hb : ∃ y ∈ b, y.a ≤ x.a)
    (hc : ∃ y ∈ c, y.a ≤ x.a) (he : Can c x → Before b c) :
    Pair (x ::ₘ b) c := by
  constructor
  · intro t h1 h2
    rw [vol_cons]
    linarith [h.1 t (h1.old hb) h2]
  intro D h1 h2
  by_cases h0 : Early b D
  · exact (h.2 D h0 h2).imp (fun a => a.growLeft hx) (fun a => a.growRight x)
  obtain ⟨v,hv,hd⟩ := h1
  rcases Multiset.mem_cons.mp hv with rfl|hv
  · right
    refine ⟨v,by simp,hd,hc,?_⟩
    intro can
    obtain ⟨y,hy,hy'⟩ := h2
    obtain ⟨z,hz,hz'⟩ := he can y hy
    exact h0 ⟨z,hz,hz'.trans hy'⟩
  exact (h0 ⟨v,hv,hd⟩).elim

theorem fresh_pair {x : Item} {c : Bin} (hc : ∃ y ∈ c, y.a ≤ x.a)
    (hn : ¬Can c x) : Pair {x} c := by
  constructor
  · intro t h1 h2
    have ha : x.a ≤ t := by simpa using h1.1
    rw [vol_singleton, add_comm]
    exact lt_of_not_ge (fun hv => hn ⟨hv,fun y hy => ha.trans (h2.2 y hy)⟩)
  intro D h1 _
  exact .inr ⟨x,by simp,by simpa [Early] using h1,hc,hn⟩

theorem update {x : Item} {l r : List Bin} (s : Move x l r)
    (h : l.Pairwise Pair) (hx : 0 < x.s)
    (hp : ∀ b ∈ l, ∃ y ∈ b, y.a ≤ x.a) : r.Pairwise Pair := by
  cases s with
  | fresh _ hn =>
    exact List.pairwise_cons.mpr ⟨fun c hc => fresh_pair (hp _ hc) (hn _ hc),h⟩
  | reuse p b q _ he =>
    have grow (c : Bin) (hc : c ∈ p ++ b :: q) (hh : Pair b c) : Pair (x ::ₘ b) c :=
      hh.grow hx (hp b (by simp)) (hp c hc) (he c hc)
    obtain ⟨hl,hr,hxq⟩ := List.pairwise_append.mp h
    obtain ⟨hb,hq⟩ := List.pairwise_cons.mp hr
    refine List.pairwise_append.mpr ⟨hl,List.pairwise_cons.mpr ⟨?_,hq⟩,?_⟩
    · exact fun c hc => grow c (by simp [hc]) (hb c hc)
    intro c hc u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact (grow c (by simp [hc]) (hxq c hc b (by simp)).symm).symm
    exact hxq c hc u (by simp [hu])

theorem history (A : Online) (h : IsEF A) {xs : List Item} (hv : Valid xs) :
    (A.run xs).Pairwise Pair := by
  induction xs with
  | nil => simp [A.nil]
  | cons x xs ih =>
    apply update (h x xs hv) (ih hv.1) hv.2.2.2.1
    intro b hb
    obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero (A.good hv.1 b hb).1
    refine ⟨y,hy,hv.2.1 y ?_⟩
    change y ∈ (xs : Bin)
    rw [← A.contents hv.1]
    exact Multiset.mem_of_le (List.single_le_sum (fun _ _ => zero_le) _ hb) hy

end OBP.EF
