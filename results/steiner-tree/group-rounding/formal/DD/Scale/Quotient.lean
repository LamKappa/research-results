import DD.Scale.Augment
import DD.Scale.Classes

namespace DD.Scale
open KSum Physical Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Network V E} {P Q : Finset E} {A : Finset (Edge V E)} {f : V → V}
  {x y z r : V} {T U M : Finset V} {vs : List V} {es : List E}

def lines (vs : List V) (es : List E) (r : V) (P : Finset E) :=
  ((es.filter fun e => decide (e ∈ P)).map (original r)) ++ vs.map pin

def colors (G : Network V E) (f : V → V) (r : V) (vs : List V) (es : List E)
    (P : Finset E) := Partition.labels (augment G f r) (lines vs es r P)

omit [DecidableEq V] in
theorem solid (full : ∀ e, e ∈ es) (P : Finset E) :
    (es.filter fun i => decide (i ∈ P)).toFinset = P := by ext;simp [full]

theorem mapped {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (l : List α) :
    (l.map f).toFinset = l.toFinset.image f := by ext;simp

theorem colors_iff (all : ∀ i, i ∈ es) (G : Network V E) (f : V → V) (r x y : V)
    (vs : List V) (P : Finset E) :
    colors G f r vs es P x = colors G f r vs es P y ↔
      Reach (augment G f r) (record P vs.toFinset ∅ r) x y := by
  rw [colors,Partition.labels_iff]
  simp [lines,record,mapped,solid all]

theorem record_mono (p : P ⊆ Q) (U M N : Finset V) (q : M ⊆ N) (r : V) :
    record P U M r ⊆ record Q U N r := by
  exact union_subset_union (union_subset_union (image_mono _ p) (Subset.refl _)) (image_mono _ q)

theorem embedded (f : V → V) (r : V) (U M : Finset V) (p : Reach G P x y) :
    Reach (augment G f r) (record P U M r) x y := by
  induction p with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨i,h,g⟩ := e
    have hi : i ∈ P := of_decide_eq_true h
    have mem : original r i ∈ record P U M r :=
      mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hi))
    exact ih.trans (step mem g)

theorem pins (G : Network V E) (f : V → V) (r : V) (P : Finset E)
    (M : Finset V) (h : x ∈ U) :
    Reach (augment G f r) (record P U M r) x (f x) :=
  step (mem_union_left _ (mem_union_right _ (mem_image_of_mem pin h))) (Or.inl rfl)

theorem spokes (G : Network V E) (f : V → V) (r : V) (P : Finset E)
    (U : Finset V) (h : x ∈ M) :
    Reach (augment G f r) (record P U M r) x r :=
  step (mem_union_right _ (mem_image_of_mem spoke h)) (Or.inl rfl)

theorem protect (G : Network V E) (f : V → V) (r : V)
    (av : ∀ v, v ∈ vs) (ea : ∀ e, e ∈ es) (P : Finset E) (T : Finset V) :
    ∀ x ∈ T, ∀ y ∈ T, f x = f y → colors G f r vs es P x = colors G f r vs es P y := by
  intro x _ y _ eq
  rw [colors_iff ea]
  have a := pins G f r P ∅ (List.mem_toFinset.mpr (av x))
  have b := pins G f r P ∅ (List.mem_toFinset.mpr (av y))
  rw [eq] at a
  exact a.trans (backwards b)

theorem no_increase (G : Network V E) (f : V → V) (r : V) (vs : List V)
    (ea : ∀ e, e ∈ es) (pq : P ⊆ Q) (T : Finset V) :
    ∀ x ∈ T, ∀ y ∈ T, colors G f r vs es P x = colors G f r vs es P y →
      colors G f r vs es Q x = colors G f r vs es Q y := by
  intro x _ y _ eq
  rw [colors_iff ea] at eq ⊢
  exact reach_mono _ (record_mono pq _ _ _ (Subset.refl _) _) eq

theorem embedded_eq (f : V → V) (r : V) (vs : List V) (ea : ∀ e, e ∈ es)
    (q : Reach G P x y) : colors G f r vs es P x = colors G f r vs es P y :=
  (colors_iff ea ..).mpr (embedded f r _ _ q)

theorem contracted_spans (av : ∀ v, v ∈ vs) (ea : ∀ e, e ∈ es)
    (fr : ∀ x ∈ T, colors G f r vs es P x ∈
        insert (colors G f r vs es P r) (M.image (colors G f r vs es P))) :
    spans (augment G f r) (record P vs.toFinset M r) (insert r (T.image f)) := by
  have basic (x y : V) (p : colors G f r vs es P x = colors G f r vs es P y) :
      Reach (augment G f r) (record P vs.toFinset M r) x y :=
    reach_mono _ (record_mono (Subset.refl _) _ _ _ (empty_subset _) _)
      ((colors_iff ea ..).mp p)
  have covered (x : V) (m : x ∈ insert r (T.image f)) :
      Reach (augment G f r) (record P vs.toFinset M r) x r := by
    rcases mem_insert.mp m with rfl|m
    · exact .refl
    obtain ⟨y,v,rfl⟩ := mem_image.mp m
    refine (backwards (pins _ _ _ _ _ (List.mem_toFinset.mpr (av y)))).trans ?_
    rcases mem_insert.mp (fr _ v) with e|e
    · exact basic _ _ e
    obtain ⟨z,p,q⟩ := mem_image.mp e
    exact (basic _ _ q.symm).trans (spokes _ _ _ _ _ p)
  exact fun x u y v => (covered x u).trans (backwards (covered y v))
end
end DD.Scale
