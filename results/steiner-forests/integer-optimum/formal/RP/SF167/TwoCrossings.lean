import RP.SF167.PublicRefund
/-! Recover the two *fixed* sides of a word from any one of its
occurrences with two distinct true owners. -/
namespace R67.Net
noncomputable section
open Finset Module Submodule
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A : Finset R} {j : Mask D} {i : R}

def onlyOne (g : Net V E D) (F : Finset E) (l : V → Bit) : Prop :=
  ∃ e ∈ F, g.jump l e ≠ 0 ∧ ∀ k ∈ F, k ≠ e → g.jump l k = 0

structure Two (g : Net V E D) (P F : Finset E) (l : V → Bit) (a b : E) : Prop where
  left : a ∈ F ∧ g.jump l a ≠ 0
  right : b ∈ F ∧ g.jump l b ≠ 0
  unique : ∀ k ∈ F, k ≠ a → k ≠ b → g.jump l k = 0
  distinct : g.owner P F a ≠ g.owner P F b

def doubles (g : Net V E D) (P F : Finset E) (Z : R → Stamp V) (A : Finset R) :=
  A.filter fun i => ∃ a b, g.Two P F (Z i).cut a b
def singles (g : Net V E D) (F : Finset E) (Z : R → Stamp V) (A : Finset R) :=
  A.filter fun i => g.onlyOne F (Z i).cut

omit [DecidableEq V] in
theorem disjoint_crossing (g : Net V E D) (P F : Finset E) (Z : R → Stamp V) (A : Finset R) :
    Disjoint (g.singles F Z A) (g.doubles P F Z A) := by
  apply disjoint_left.mpr
  intro i hs hd
  obtain ⟨e,_,_,hu⟩ := (mem_filter.mp hs).2
  obtain ⟨a,b,h⟩ := (mem_filter.mp hd).2
  have hl : a = e := by by_contra hn; exact h.left.2 (hu _ h.left.1 hn)
  have hr : b = e := by by_contra hn; exact h.right.2 (hu _ h.right.1 hn)
  exact h.distinct (by rw [hl,hr])

namespace Two
variable {l : V → Bit} {a b : E} (h : g.Two P F l a b)
include h
omit [DecidableEq V] in
theorem word_split (hr : g.Routing P F s) (hp : g.closed P l) :
    s a + s b = g.sig l := by
  have hn : a ≠ b := fun eq => h.distinct (congrArg _ eq)
  have sub : ({a,b} : Finset E) ⊆ F := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact h.left.1
    · exact h.right.1
  have eq : (∑ i ∈ ({a,b}:Finset E), g.jump l i • s i) =
      ∑ i ∈ F, g.jump l i • s i := by
    apply sum_subset sub
    intro i hi hn'
    simp only [mem_insert,mem_singleton,not_or] at hn'
    rw [h.unique _ hi hn'.1 hn'.2,zero_smul]
  rw [sum_pair hn,(bit_cases _).resolve_left h.left.2,(bit_cases _).resolve_left h.right.2,
    one_smul,one_smul,g.routed_sum hr hp] at eq
  exact eq

theorem recover (hf : g.Minimal P F) (hr : g.Routing P F s) (hp : g.closed P l) :
    g.isolate P F (g.owner P F a) (g.sig l) = s a := by
  rw [← h.word_split hr hp,map_add,g.isolate_row hf hr h.left.1,
    g.isolate_row hf hr h.right.1,ite_eq_left rfl,ite_eq_right h.distinct.symm,add_zero]

theorem different_single (hf : g.Minimal P F) (hr : g.Routing P F s)
    (hp : g.closed P l) {i : E} (hi : i ∈ F) : s i ≠ g.sig l := by
  intro he
  have hx := h.recover hf hr hp
  rw [← he,g.isolate_row hf hr hi] at hx
  split at hx
  next =>
    apply g.min_used hf hr h.right.1
    have h0 := h.word_split hr hp
    rw [← he,hx] at h0
    exact add_left_cancel (h0.trans (add_zero _).symm)
  next => exact g.min_used hf hr h.left.1 hx.symm

theorem same_pair (hf : g.Minimal P F) (hr : g.Routing P F s) (hp : g.closed P l)
    {l' : V → Bit} {a' b' : E}
    (h' : g.Two P F l' a' b') (hp' : g.closed P l') (he : g.sig l = g.sig l') :
    (s a=s a' ∧ s b=s b') ∨ (s a=s b' ∧ s b=s a') := by
  have hx := h.recover hf hr hp
  have hs := h.word_split hr hp
  have ht := h'.word_split hr hp'
  rw [he,← ht,map_add,g.isolate_row hf hr h'.left.1,g.isolate_row hf hr h'.right.1] at hx
  have hsum := hs.trans (he.trans ht.symm)
  split_ifs at hx
  next h1 h2 => exact False.elim (h'.distinct (h1.trans h2.symm))
  next =>
    rw [add_zero] at hx
    rw [← hx] at hsum
    exact .inl ⟨hx.symm,add_left_cancel hsum⟩
  next =>
    rw [zero_add] at hx
    rw [← hx,add_comm (s a') (s b')] at hsum
    exact .inr ⟨hx.symm,add_left_cancel hsum⟩
  next =>
    simp only [add_zero] at hx
    exact False.elim (g.min_used hf hr h.left.1 hx.symm)
end Two


omit [Fintype V] [DecidableEq E] [DecidableEq V] in
theorem first_crossing {i : R} (hh : g.Funded P Z A)
    (hr : g.Routing P F s) (hi : i ∈ g.singles F Z A) :
    ∃ e ∈ F, g.jump (Z i).cut e ≠ 0 ∧ s e = g.word Z i := by
  obtain ⟨ha,h1⟩ := mem_filter.mp hi
  obtain ⟨e,he,hj,hu⟩ := h1
  exact ⟨e,he,hj,(g.unique_row hr he (hh.old i ha) hj hu).symm⟩

variable [Fintype D]

def twoAt (g : Net V E D) (P F : Finset E) (Z : R → Stamp V)
    (A : Finset R) := fiber (g.doubles P F Z A) (g.word Z)

omit [DecidableEq V] in
theorem twoAt_sub : g.twoAt P F Z A j ⊆ fiber A (g.word Z) j :=
  filter_subset_filter _ (filter_subset _ _)

theorem sides_exist (hf : g.Minimal P F) (hr : g.Routing P F s)
    (hh : g.Funded P Z A) :
    ∃ l r : Mask D → Mask D,
    (∀ j, (g.twoAt P F Z A j).Nonempty → l j + r j = j) ∧
    (∀ j, ∀ i ∈ g.twoAt P F Z A j, ∀ v ∈ ({l j,r j} : Finset (Mask D)),
      ∃ e ∈ F, s e = v ∧ g.jump (Z i).cut e ≠ 0) := by
  let K := g.twoAt P F Z A
  have hh' : ∀ j, ∃ x y : Mask D,
      ((K j).Nonempty → x + y = j) ∧
      ∀ i ∈ K j, ∀ v ∈ ({x,y} : Finset (Mask D)),
        ∃ e ∈ F, s e = v ∧ g.jump (Z i).cut e ≠ 0 := by
    intro j
    rcases (K j).eq_empty_or_nonempty with h0|⟨i,hi⟩
    · exact ⟨0,0,by simp [h0]⟩
    obtain ⟨hd,he⟩ := mem_filter.mp hi
    obtain ⟨ha,hx⟩ := mem_filter.mp hd
    obtain ⟨a,b,hb⟩ := hx
    refine ⟨s a,s b,fun _ => (hb.word_split hr (hh.old _ ha)).trans he,?_⟩
    intro k hk v hv
    obtain ⟨hd',he'⟩ := mem_filter.mp hk
    obtain ⟨ha',hx'⟩ := mem_filter.mp hd'
    obtain ⟨a',b',hb'⟩ := hx'
    have heq := hb.same_pair hf hr (hh.old _ ha) hb' (hh.old _ ha') (he.trans he'.symm)
    have hl : s a'=v ∨ s b'=v := by
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl <;> rcases heq with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact .inl h1.symm
      · exact .inr h1.symm
      · exact .inr h2.symm
      · exact .inl h2.symm
    rcases hl with hl|hl
    · exact ⟨_,hb'.left.1,hl,hb'.left.2⟩
    · exact ⟨_,hb'.right.1,hl,hb'.right.2⟩
  choose l r hs hr' using hh'
  exact ⟨l,r,hs,hr'⟩

theorem not_single (hf : g.Minimal P F) (hr : g.Routing P F s)
    (hh : g.Funded P Z A) {j} (hj : (g.twoAt P F Z A j).Nonempty)
    {i} (hi : i ∈ g.singles F Z A) : g.word Z i ≠ j := by
  obtain ⟨k,hk⟩ := hj
  obtain ⟨hd,he⟩ := mem_filter.mp hk
  obtain ⟨ha,hx⟩ := mem_filter.mp hd
  obtain ⟨a,b,hb⟩ := hx
  obtain ⟨e,he',_,eq⟩ := first_crossing hh hr hi
  exact fun h => hb.different_single hf hr (hh.old _ ha) he' (eq.trans (h.trans he.symm))

end
end R67.Net
