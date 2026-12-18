import RP.SF85.AnchorCost
namespace R85.ForestDP
open Finset
variable {V E D R : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → V × V) {w : Leaf V E} {es : List E}
    {g : Net V E D} {A : Finset V} {a : Input V E R}


def orientations (es : List E) :=
  es.flatMap fun i => [Leaf.mk (ends i).1 (ends i).2 i,Leaf.mk (ends i).2 (ends i).1 i]

def terminal (es : List E) (w : Leaf V E) :=
  es.all fun i => decide (i=w.edge ∨ (ends i).1≠w.x ∧ (ends i).2≠w.x)

def removeAll (es : List E) (i : E) := es.filter fun j => decide (j≠i)

def schedule : ℕ → List E → List (Leaf V E)
  | 0,_ => []
  | n+1,es => match (orientations ends es).find? (terminal ends es) with
    | none => []
    | some w => w :: schedule n (removeAll es w.edge)

omit [DecidableEq V] [DecidableEq E] in
theorem orientation_list (es : List E) :
    w ∈ orientations ends es ↔ w.edge ∈ es ∧
      (ends w.edge = (w.x,w.y) ∨ ends w.edge = (w.y,w.x)) := by
  constructor
  · intro h
    obtain ⟨i,hi,hw⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp hw with rfl|h
    · exact ⟨hi,.inl rfl⟩
    obtain rfl := List.mem_singleton.mp h
    exact ⟨hi,.inr rfl⟩
  rintro ⟨hi,he⟩
  refine List.mem_flatMap.mpr ⟨w.edge,hi,?_⟩
  rcases he with he|he <;> rw [he]
  · exact List.mem_cons_self ..
  exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

omit [DecidableEq V] in
theorem removeAll_set (es : List E) (i : E) :
    (removeAll es i).toFinset=es.toFinset.erase i := by
  ext j
  simp [removeAll,and_comm]

theorem sound (hf : g.forest es.toFinset) (hA : g.vertices es.toFinset ⊆ A)
    (he : a.ends=g.ends) (ht : (orientations g.ends es).find? (terminal g.ends es) = some w) :
    CanPeel a A es.toFinset w ∧
      g.vertices (es.toFinset.erase w.edge) ⊆ A.erase w.x := by
  obtain ⟨hi,hx⟩ := (orientation_list g.ends _).mp (List.mem_of_find?_eq_some ht)
  have hm := List.mem_toFinset.mpr hi
  have h₀ := List.find?_some ht
  unfold terminal at h₀
  have h1 := List.all_eq_true.mp h₀
  have h2 (j) (hj : j ∈ es.toFinset.erase w.edge) :
      (g.ends j).1≠w.x ∧ (g.ends j).2≠w.x := by
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    exact (of_decide_eq_true (h1 j (List.mem_toFinset.mp hj))).resolve_left hn
  have hn : w.x≠w.y := by
    have hh := g.forest_neq hf hm
    rcases hx with h|h <;> rw [h] at hh
    · exact hh
    exact hh.symm
  have h3 : Net.Trim.Leaf g es.toFinset w.x w.y w.edge := by
    refine ⟨hm,hx,hn,?_⟩
    intro j hj h
    by_contra hn
    have hh := h2 j (mem_erase.mpr ⟨hn,hj⟩)
    exact h.elim (Ne.symm hh.1) (Ne.symm hh.2)
  have hh := h3.points hA
  exact ⟨⟨hh.1,hh.2,hn,hm,by rw [he];exact hx,by rw [he];exact h2⟩,h3.remain hA⟩

theorem complete [Fintype V] (hf : g.forest es.toFinset)
    (ht : (orientations g.ends es).find? (terminal g.ends es)=none) :
    es.toFinset = ∅ := by
  by_contra hn
  obtain ⟨x,v,i,h⟩ := Net.Trim.take_leaf g hf (nonempty_iff_ne_empty.mpr hn)
  let w : Leaf V E := ⟨x,v,i⟩
  have hw : w ∈ orientations g.ends es := (orientation_list _ _).mpr
    ⟨List.mem_toFinset.mp h.edge,h.relative⟩
  apply List.find?_eq_none.mp ht w hw
  apply List.all_eq_true.mpr
  intro j hj
  apply decide_eq_true
  by_cases he : j=i
  · exact .inl he
  have hu := h.unique j (List.mem_toFinset.mpr hj)
  exact .inr ⟨fun hh => he (hu (.inl hh.symm)),fun hh => he (hu (.inr hh.symm))⟩

theorem scheduled [Fintype V] (he : a.ends=g.ends) (n : ℕ) (hn : es.toFinset.card ≤ n)
    (hf : g.forest es.toFinset) (hA : g.vertices es.toFinset ⊆ A) :
    Order a A es.toFinset (schedule g.ends n es) := by
  induction n generalizing A es with
  | zero =>
    rw [schedule,card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)]
    exact .nil
  | succ n ih =>
    rw [schedule]
    split
    next h => rw [complete hf h]; exact .nil
    next w h =>
      obtain ⟨h1,h2⟩ := sound hf hA he h
      apply Order.step h1
      rw [← removeAll_set]
      refine ih ?_ ?_ ?_ <;> rw [removeAll_set]
      · have := card_lt_card (erase_ssubset h1.edge)
        omega
      · exact g.forest_sub hf (erase_subset _ _)
      exact h2
end R85.ForestDP

