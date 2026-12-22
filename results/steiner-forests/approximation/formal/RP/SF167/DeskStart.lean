import RP.SF167.DeskBoard
namespace R67.Net.Band
noncomputable section
open Finset
open scoped Classical
open Collection ForestDP
variable {V E D : Type} [QCode V] [QCode E] [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p q : V → ℚ} {k m n : ℕ}
namespace Desk
variable {h f e : Claim V E}

variable {t₀ : Table g N p L} {m₀ u₀ : V → V → ℚ} {f₀ : V → V → Claim V E}
  {w₀ : List (V × V)} {τ : List V}

variable {j₀ : Note V ℚ}

def fitting (g : Net V E D) (N : Finset E) (x y : V) :=
  N.filter fun i => (g.ends i = (x,y) ∨ g.ends i = (y,x)) ∧ g.cost i = baseCost g N x y

def rawEdge (g : Net V E D) (N : Finset E) (x y : V) :=
  match (@Finset.serial E g.data.codeE (fitting g N x y)).head? with
  | some e => {e}
  | none => N

omit [Fintype V] in
omit [QCode V] [QCode E] in
theorem raw_ok (hw : g.walk N x y) :
    let C := rawEdge g N x y
    C ⊆ N ∧ g.walk C x y ∧ g.bill C ≤ baseCost g N x y := by
  let _ := g.data.codeE
  unfold rawEdge
  cases he : (@Finset.serial E g.data.codeE (fitting g N x y)).head? with
  | some i =>
    have hh : i ∈ fitting g N x y :=
      mem_serial.mp (List.mem_of_mem_head? (by simp [he]))
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hh
    have h' : g.StepEdge N i x y := ⟨h1,h2⟩
    exact ⟨singleton_subset_iff.mpr h1,h'.path,by simp [bill,h3]⟩
  | none =>
    refine ⟨Subset.refl _,hw,?_⟩
    have h' : baseCost g N x y ∈ basePrices g N x y := min'_mem _ _
    rcases mem_insert.mp h' with h|h
    · exact h.ge
    obtain ⟨i,hi,he'⟩ := mem_image.mp h
    have hh : i ∈ fitting g N x y := mem_filter.mpr
      ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2,he'⟩
    have hi' := mem_serial.mpr hh
    rw [List.head?_eq_none_iff.mp he] at hi'
    contradiction

def rawList (g : Net V E D) (N : Finset E) : List (V × V) → Finset E
  | [] => ∅
  | (x,y)::l => rawEdge g N x y ∪ rawList g N l

omit [Fintype V] in
omit [QCode V] [QCode E] in
theorem Flight.cost (h : Flight g N (baseCost g N) x y j₀) :
    let C := rawList g N j₀.trace
    C ⊆ N ∧ g.walk C x y ∧ g.bill C ≤ j₀.fee := by
  induction h with
  | stay =>
    exact ⟨empty_subset _,g.walk_self _ _,(g.bill_empty).le⟩
  | go hw _ ih =>
    obtain ⟨ha,hb,hc⟩ := raw_ok hw
    exact ⟨union_subset ha ih.1,g.walk_trans (g.lift_walk hb subset_union_left)
      (g.lift_walk ih.2.1 subset_union_right),
      (g.union_le _ _).trans (add_le_add hc ih.2.2)⟩

def originals (g : Net V E D) (N : Finset E) (routes : V → V → Note V ℚ) : Sheet V E :=
  square univ.serial (nil V E) fun x y => ⟨rawList g N (routes x y).trace,∅⟩

def origins (g : Net V E D) (N : Finset E) : Sheet V E :=
  originals g N (routeGrid g N (baseCost g N))

omit [QCode E] in
theorem supports_origin (g : Net V E D) (N : Finset E) (p : V → ℚ) :
    Supports g N p ∅ (routeCost g N (baseCost g N)) (origins g N) := by
  intro x y hw
  obtain ⟨hf,_,he⟩ := grid_spec base_nn hw
  obtain ⟨h1,h2,h3⟩ := hf.cost
  rw [origins,originals,square_eq (by simp)]
  refine ⟨h1,Subset.refl _,?_,?_⟩
  · intro v hv
    simp only [union_empty,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact g.walk_self _ _
    exact h2
  simpa [debit,net,value] using h3.trans_eq he
end Desk
end
end R67.Net.Band
