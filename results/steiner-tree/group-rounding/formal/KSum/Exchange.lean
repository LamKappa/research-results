import KSum.Physical

/- Truncated Kruskal on lists of physical edge IDs. The new list has priority,
   even if the same ID also occurs in the old list. Theorems use finsets only
   to specify the result of the executable list operations. -/
namespace KSum.Kruskal

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable (G : Network V E)

/-- Replay a list of component mergers, oldest first. -/
def label : List (V × V) → V → V
  | [], x => x
  | (a, b) :: l, x =>
    let y := label l x
    if y = b then a else y

/-- Each edge contributes one instruction, joining the two current labels.
    A redundant edge contributes an identity instruction. -/
def mergers : List E → List (V × V)
  | [] => []
  | e :: es =>
    let l := mergers es
    (label l (G.ends e).1, label l (G.ends e).2) :: l

omit [DecidableEq V] in
private theorem edge {F : Finset E} {e : E} (he : e ∈ F) :
    Physical.Reach G F (G.ends e).1 (G.ends e).2 :=
  .tail .refl ⟨e, by simp [Physical.active, he], Or.inl (Prod.eta _)⟩

private theorem merge_eq (a b x y : V) :
    (if x = b then a else x) = (if y = b then a else y) ↔
    x = y ∨ (x = a ∧ b = y) ∨ (x = b ∧ a = y) := by
  split_ifs <;> grind

theorem label_eq (l : List E) (u v : V) :
    label (mergers G l) u = label (mergers G l) v ↔ Physical.Reach G l.toFinset u v := by
  induction l generalizing u v with
  | nil =>
    simp only [mergers, label, List.toFinset_nil]
    constructor
    · rintro rfl
      exact .refl
    · intro h
      induction h with
      | refl => rfl
      | tail _ hstep _ =>
        obtain ⟨e, h, _⟩ := hstep
        simp [Physical.active] at h
  | cons e es ih =>
    simp only [mergers, label, merge_eq, List.toFinset_cons]
    constructor
    · rintro (h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
      · exact Physical.reach_mono G (Finset.subset_insert ..) ((ih _ _).mp h)
      · exact Network.compose G
          (Physical.reach_mono G (Finset.subset_insert ..) ((ih _ _).mp h₁))
          (Network.compose G (edge G (Finset.mem_insert_self ..))
            (Physical.reach_mono G (Finset.subset_insert ..) ((ih _ _).mp h₂)))
      · exact Network.compose G
          (Physical.reach_mono G (Finset.subset_insert ..) ((ih _ _).mp h₁))
          (Network.compose G
            (.tail .refl ⟨e, by simp [Physical.active], Or.inr (Prod.eta _)⟩)
            (Physical.reach_mono G (Finset.subset_insert ..) ((ih _ _).mp h₂)))
    · intro h
      simpa only [ih] using Physical.reach_insert_cases G h

/-- Read the tail first. Storing a descending list implements increasing
    weight order. The seed list is kept separately and never removed. -/
def scan (s : ℕ) (B : List E) : List E → List E
  | [] => []
  | j :: es =>
    let R := scan s B es
    let F := R ++ B
    let m := mergers G F
    if F.toFinset.card < s ∧ label m (G.ends j).1 ≠ label m (G.ends j).2
      then j :: R else R

open scoped Classical in
private theorem scan_step (s : ℕ) (B : List E) (j : E) (es : List E) :
    scan G s B (j :: es) =
      let R := scan G s B es
      let F := R.toFinset ∪ B.toFinset
      if F.card < s ∧ ¬ Physical.Reach G F (G.ends j).1 (G.ends j).2
        then j :: R else R := by
  classical
  simp only [scan, ne_eq, label_eq, List.toFinset_append]

omit [DecidableEq V] in
private theorem lift_insert {X Y : Finset E} {j : E}
    (h : ∀ u v, Physical.Reach G X u v → Physical.Reach G Y u v) {u v : V}
    (hr : Physical.Reach G (insert j X) u v) :
    Physical.Reach G (insert j Y) u v := by
  refine Physical.lift_witness_reach G G ?_ hr
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact edge G (Finset.mem_insert_self ..)
  · exact Physical.reach_mono G (Finset.subset_insert ..) (h _ _ (edge G hi))

/-- At every stopping point the selected set is a forest, never exceeds
    the cap, and either fills it or spans all scanned edges and the seed. -/
theorem scan_spec (s : ℕ) (B l : List E)
    (hf : Physical.Forest G B.toFinset) (hc : B.toFinset.card ≤ s) :
    let R := (scan G s B l).toFinset
    let F := R ∪ B.toFinset
    R ⊆ l.toFinset ∧ Disjoint R B.toFinset ∧ Physical.Forest G F ∧ F.card ≤ s ∧
      (F.card = s ∨ ∀ u v, Physical.Reach G (l.toFinset ∪ B.toFinset) u v →
        Physical.Reach G F u v) := by
  classical
  induction l with
  | nil => simp [scan, hf, hc]
  | cons j es ih =>
    let R := (scan G s B es).toFinset
    let F := R ∪ B.toFinset
    obtain ⟨hsub, hd, hfor, hbd, hp⟩ := ih
    rw [scan_step]
    dsimp only
    split
    · rename_i ht
      have hnot : j ∉ F := fun hj => ht.2 (edge G hj)
      have hsep : j ∉ B.toFinset := fun hj => hnot (Finset.mem_union_right _ hj)
      simp only [List.toFinset_cons, Finset.insert_union]
      refine ⟨Finset.insert_subset_insert j hsub, Finset.disjoint_insert_left.mpr ⟨hsep, hd⟩,
        (Physical.forest_insert_iff G hnot).mpr ⟨hfor, ht.2⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hnot]
        exact ht.1
      · exact Or.inr (fun _ _ => lift_insert G (hp.resolve_left (ne_of_lt ht.1)))
    · rename_i ht
      refine ⟨hsub.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert ..),
        hd, hfor, hbd, ?_⟩
      by_cases heq : F.card = s
      · exact Or.inl heq
      have hj : Physical.Reach G F (G.ends j).1 (G.ends j).2 := by
        by_contra hn
        exact ht ⟨lt_of_le_of_ne hbd heq, hn⟩
      rw [List.toFinset_cons, Finset.insert_union]
      exact Or.inr (fun _ _ h =>
        Physical.reach_insert_of_joined G hj (lift_insert G (hp.resolve_left heq) h))

private theorem scan_mem (s : ℕ) (B l : List E) {i : E}
    (hi : i ∈ scan G s B l) : i ∈ l := by
  induction l with
  | nil => exact hi
  | cons j es ih =>
    rw [scan_step] at hi
    dsimp only at hi
    split at hi
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hi)
    · exact List.mem_cons_of_mem _ (ih hi)

/-- Every downward closed portion of the input makes the same decisions
    when scanned alone, including the entire block of ties at the boundary. -/
theorem scan_filter (s : ℕ) (B l : List E) (p : E → Bool)
    (hp : l.Pairwise (fun i j => p i = true → p j = true)) :
    (scan G s B l).filter p = scan G s B (l.filter p) := by
  induction l with
  | nil => rfl
  | cons j es ih =>
    obtain ⟨hpre, htail⟩ := List.pairwise_cons.mp hp
    by_cases hj : p j = true
    · have hall : (j :: es).filter p = j :: es := by
        refine List.filter_eq_self.mpr ?_
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact hj
        · exact hpre i hi hj
      rw [hall]
      apply List.filter_eq_self.mpr
      have hsub := List.filter_eq_self.mp hall
      intro i hi
      exact hsub i (scan_mem G s B (j :: es) hi)
    · simp only [List.filter_cons, hj]
      rw [scan_step]
      dsimp only
      split <;> simpa [List.filter_cons, hj] using ih htail

variable {α : Type} [LinearOrder α]

/-- Stable descending sort. The scan reads the result from right to left. -/
def order (w : E → α) (l : List E) :=
  l.mergeSort (fun i j => decide (w j ≤ w i))

omit [DecidableEq V] in
theorem order_set (w : E → α) (l : List E) : (order w l).toFinset = l.toFinset := by
  ext i
  simp [order]

omit [DecidableEq V] [DecidableEq E] in
private theorem sorted (w : E → α) (l : List E) :
    (order w l).Pairwise (fun i j => w j ≤ w i) := by
  let le := fun i j => decide (w j ≤ w i)
  have h₁ : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le, decide_eq_true_eq]
    exact fun _ _ _ h h' => h'.trans h
  have h₂ : ∀ a b, (le a b || le b a) = true := by
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  exact (List.pairwise_mergeSort h₁ h₂ l).imp (fun h => of_decide_eq_true h)

/-- A single sorted scan suffices simultaneously for every weight cut.
    Either the accepted light edges and seed exhaust the cap, or they
    preserve every connection of the whole light pool with the seed. -/
theorem scan_threshold (s : ℕ) (B l : List E) (w : E → α)
    (hf : Physical.Forest G B.toFinset) (hc : B.toFinset.card ≤ s)
    (p : E → Prop) [DecidablePred p] (hp : ∀ i j, w j ≤ w i → p i → p j) :
    let R := (scan G s B (order w l)).toFinset
    let F := R.filter p ∪ B.toFinset
    F.card = s ∨ ∀ u v, Physical.Reach G (l.toFinset.filter p ∪ B.toFinset) u v →
      Physical.Reach G F u v := by
  let q := fun i => decide (p i)
  have hq : (order w l).Pairwise (fun i j => q i = true → q j = true) := by
    simp only [q, decide_eq_true_eq]
    exact (sorted w l).imp (fun h => hp _ _ h)
  have h := (scan_spec G s B ((order w l).filter q) hf hc).2.2.2.2
  rw [← scan_filter G s B _ q hq] at h
  simpa only [List.toFinset_filter, order_set, q, decide_eq_true_eq] using h

/-- Accept new edges first, then scan old ones. The two output lists
    contain retained old edges and accepted new edges, respectively. -/
def exchange (s : ℕ) (S A : List E) (w : E → α) : List E × List E :=
  let B := scan G s [] A
  (scan G s B (order w S), B)

omit [DecidableEq V] in
private theorem lift_union {B A L : Finset E}
    (h : ∀ u v, Physical.Reach G A u v → Physical.Reach G B u v) {u v : V}
    (hr : Physical.Reach G (L ∪ A) u v) : Physical.Reach G (L ∪ B) u v := by
  refine Physical.lift_witness_reach G G ?_ hr
  intro j hj
  rcases Finset.mem_union.mp hj with hj | hj
  · exact edge G (Finset.mem_union_left _ hj)
  · exact Physical.reach_mono G Finset.subset_union_right (h _ _ (edge G hj))

/-- Both passes together, with no disjointness or feasibility assumption
    on the input. Only the accepted occurrences need to be disjoint. -/
theorem exchange_spec (s : ℕ) (S A : List E) (w : E → α) :
    let R := (exchange G s S A w).1.toFinset
    let B := (exchange G s S A w).2.toFinset
    R ⊆ S.toFinset ∧ B ⊆ A.toFinset ∧ Disjoint R B ∧
      Physical.Forest G (R ∪ B) ∧ (R ∪ B).card ≤ s ∧
      ∀ (p : E → Prop) [DecidablePred p], (∀ i j, w j ≤ w i → p i → p j) →
        let F := R.filter p ∪ B
        F.card = s ∨ ∀ u v, Physical.Reach G (S.toFinset.filter p ∪ A.toFinset) u v →
          Physical.Reach G F u v := by
  let init := scan G s [] A
  let B := init.toFinset
  have hnil : Physical.Forest G ([] : List E).toFinset := by simp [Physical.Forest]
  obtain ⟨hsub, _, hf, hbd, hfull⟩ := scan_spec G s [] A hnil (by simp)
  simp only [List.toFinset_nil, Finset.union_empty] at hf hbd hfull
  obtain ⟨hr, hd, hfor, hcard, _⟩ := scan_spec G s init (order w S) hf hbd
  rw [order_set] at hr
  refine ⟨hr, hsub, hd, hfor, hcard, ?_⟩
  intro p inst hp
  let R := (scan G s init (order w S)).toFinset
  rcases hfull with heq | hlift
  · have hle : s ≤ (R.filter p ∪ B).card :=
      heq ▸ Finset.card_le_card (Finset.subset_union_right (s₁ := R.filter p) (s₂ := B))
    have hup : (R.filter p ∪ B).card ≤ s :=
      (Finset.card_le_card (Finset.union_subset_union
        (Finset.filter_subset p R) (Finset.Subset.refl B))).trans hcard
    exact Or.inl (le_antisymm hup hle)
  · rcases scan_threshold G s init S w hf hbd p hp with heq | hreach
    · exact Or.inl heq
    · exact Or.inr fun u v h => hreach u v (lift_union G hlift h)

/-- A feasible comparison forest in the total pool forces saturation.
    This also applies to an ordinary truncated Kruskal run with no seed. -/
theorem exchange_saturates (s : ℕ) (S A : List E) (w : E → α)
    (T : Finset V) (X : Finset E)
    (hends : ∀ j ∈ S.toFinset ∪ A.toFinset, (G.ends j).1 ∈ T ∧ (G.ends j).2 ∈ T)
    (hsub : X ⊆ S.toFinset ∪ A.toFinset) (hx : Physical.Forest G X) (hsize : s ≤ X.card) :
    let R := (exchange G s S A w).1.toFinset
    let B := (exchange G s S A w).2.toFinset
    (R ∪ B).card = s := by
  obtain ⟨hr, hb, _, hf, hc, hall⟩ := exchange_spec G s S A w
  have hp := hall (fun _ => True) (fun _ _ _ _ => trivial)
  simp only [Finset.filter_true] at hp
  rcases hp with heq | hreach
  · exact heq
  by_contra hn
  have hlt := lt_of_lt_of_le (lt_of_le_of_ne hc hn) hsize
  obtain ⟨j, hj, hnot, ht⟩ := Physical.forest_augment G hf hx
    (fun i hi => hends i (Finset.union_subset_union hr hb hi))
    (fun i hi => hends i (hsub hi)) hlt
  exact ((Physical.forest_insert_iff G hnot).mp ht).2 (hreach _ _ (edge G (hsub hj)))

end KSum.Kruskal

namespace KSum

variable {V : Type} [DecidableEq V]

/-- The exchange reads actual edge lists. For finite-set inputs any listing
    suffices. The retired set consists of the old IDs absent from the retained
    list, including any IDs accepted from the new list instead. -/
theorem greedy_base_filter {α : Type} [LinearOrder α]
    (T : Finset V) (S A : Finset (V × V)) (w : V × V → α)
    (hf : Physical.Forest (pairs V) S) (hi : inside S T) (ia : inside A T) :
    ∃ D B : Finset (V × V), D ⊆ S ∧ B ⊆ A ∧ Disjoint (S \ D) B ∧
      Physical.Forest (pairs V) ((S \ D) ∪ B) ∧ ((S \ D) ∪ B).card = S.card ∧
      ∀ (p : V × V → Prop) [DecidablePred p], (∀ i j, w j ≤ w i → p i → p j) →
        let L := S.filter p
        let Z := (L \ D) ∪ B
        Z.card = S.card ∨ (∀ u v, Physical.Reach (pairs V) (L ∪ A) u v →
          Physical.Reach (pairs V) Z u v) := by
  let F := Kruskal.exchange (pairs V) S.card S.toList A.toList w
  let R := F.1.toFinset
  let B := F.2.toFinset
  obtain ⟨hr, hb, hd, hfor, _, hall⟩ :=
    Kruskal.exchange_spec (pairs V) S.card S.toList A.toList w
  rw [Finset.toList_toFinset] at hr hb
  have hc : (R ∪ B).card = S.card := by
    refine Kruskal.exchange_saturates (pairs V) S.card S.toList A.toList w T S ?_ ?_ hf le_rfl
    · rw [Finset.toList_toFinset, Finset.toList_toFinset]
      exact fun j hj => (Finset.mem_union.mp hj).elim (hi j) (ia j)
    · rw [Finset.toList_toFinset]
      exact Finset.subset_union_left
  refine ⟨S \ R, B, Finset.sdiff_subset, hb, ?_⟩
  rw [Finset.sdiff_sdiff_eq_self hr]
  refine ⟨hd, hfor, hc, ?_⟩
  intro p inst hp
  have heq : S.filter p \ (S \ R) = R.filter p := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · exact fun h => ⟨by by_contra hn; exact h.2 ⟨h.1.1, hn⟩, h.1.2⟩
    · exact fun h => ⟨⟨hr h.1, h.2⟩, fun hh => hh.2 h.1⟩
  dsimp only
  rw [heq]
  simpa only [Finset.toList_toFinset] using hall p hp

/-- Strict light cut for summation over the sorted price chain. -/
theorem greedy_base_lt (T : Finset V) (S A : Finset (V × V)) (w : V × V → ℝ)
    (hf : Physical.Forest (pairs V) S) (hi : inside S T) (ia : inside A T) :
    ∃ D B : Finset (V × V), D ⊆ S ∧ B ⊆ A ∧ Disjoint (S \ D) B ∧
      Physical.Forest (pairs V) ((S \ D) ∪ B) ∧ ((S \ D) ∪ B).card = S.card ∧
      ∀ t : ℝ, let L := S.filter (fun j => w j < t)
               let Z := (L \ D) ∪ B
               Z.card = S.card ∨ (∀ u v, Physical.Reach (pairs V) (L ∪ A) u v →
                 Physical.Reach (pairs V) Z u v) := by
  obtain ⟨D, B, hD, hB, hd, hfor, hc, hp⟩ := greedy_base_filter T S A w hf hi ia
  exact ⟨D, B, hD, hB, hd, hfor, hc, fun t =>
    hp (fun j => w j < t) (fun _ _ h h' => lt_of_le_of_lt h h')⟩

/-- Closed light cut, using the same tie handling as the strict one. -/
theorem greedy_base (T : Finset V) (S A : Finset (V × V)) (w : V × V → ℝ)
    (hf : Physical.Forest (pairs V) S) (hi : inside S T) (ia : inside A T) :
    ∃ D B : Finset (V × V), D ⊆ S ∧ B ⊆ A ∧ Disjoint (S \ D) B ∧
      Physical.Forest (pairs V) ((S \ D) ∪ B) ∧ ((S \ D) ∪ B).card = S.card ∧
      ∀ t : ℝ, let L := S.filter (fun j => w j ≤ t)
               let Z := (L \ D) ∪ B
               Z.card = S.card ∨ (∀ u v, Physical.Reach (pairs V) (L ∪ A) u v →
                 Physical.Reach (pairs V) Z u v) := by
  obtain ⟨D, B, hD, hB, hd, hfor, hc, hp⟩ := greedy_base_filter T S A w hf hi ia
  exact ⟨D, B, hD, hB, hd, hfor, hc, fun t =>
    hp (fun j => w j ≤ t) (fun _ _ h h' => h.trans h')⟩

end KSum

namespace KSum

variable {V : Type} [DecidableEq V]

/-- Only the equivalence induced by the labels matters. The labels themselves
    need not belong to the terminal set. -/
theorem parts_card (T : Finset V) (L : Finset (V × V)) (p : V → V)
    (hl : Physical.Forest (pairs V) L) (il : inside L T) (hp : induces L p) :
    parts T p + L.card = T.card := by
  obtain ⟨_, ⟨R, hR, rfl⟩, hr⟩ := Physical.forest_card_quota (pairs V) L T hl il
  have heq : T.image p = R.image p := by
    refine Finset.Subset.antisymm ?_ (Finset.image_mono p hR.subset)
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, huv⟩ := hR.covers u hu
    exact Finset.mem_image.mpr ⟨v, hv, ((hp u v).mpr huv).symm⟩
  have hinj : Set.InjOn p (R : Set V) :=
    fun u hu v hv he => hR.separate u hu v hv ((hp u v).mp he)
  rw [parts, heq, Finset.card_image_of_injOn hinj]
  exact hr

/-- If B preserves all L-connections and connects K, at most one representative
    of B can have a label seen on K. Thus B gains at least the capped number
    of merges contributed by K, even if L is not literally a subset of B. -/
theorem rank_cover (T K : Finset V) (k : ℕ) (L B : Finset (V × V)) (p : V → V)
    (hK : K ⊆ T) (hl : Physical.Forest (pairs V) L) (il : inside L T) (hp : induces L p)
    (hb : Physical.Forest (pairs V) B) (ib : inside B T)
    (hdom : ∀ u v, Physical.Reach (pairs V) L u v → Physical.Reach (pairs V) B u v)
    (hs : spans (pairs V) B K) :
    L.card + contribution T k p K ≤ B.card := by
  obtain ⟨_, ⟨R, hR, rfl⟩, hr⟩ := Physical.forest_card_quota (pairs V) B T hb ib
  have lift (u v : V) (e : p u = p v) : Physical.Reach (pairs V) B u v :=
    hdom u v ((hp u v).mp e)
  have hinj : Set.InjOn p (R : Set V) :=
    fun u hu v hv e => hR.separate u hu v hv (lift u v e)
  have hmeet : (R.image p ∩ K.image p).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxr, hxk⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyr, hyk⟩ := Finset.mem_inter.mp hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxr
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hyr
    obtain ⟨a, ha, eau⟩ := Finset.mem_image.mp hxk
    obtain ⟨b, hb', ebv⟩ := Finset.mem_image.mp hyk
    apply congrArg p
    apply hR.separate u hu v hv
    exact Network.compose (pairs V) (lift u a eau.symm)
      (Network.compose (pairs V) (hs a ha b hb') (lift b v ebv))
  have hsub : R.image p ⊆ T.image p := Finset.image_mono p hR.subset
  have hboth : R.image p ∪ K.image p ⊆ T.image p :=
    Finset.union_subset hsub (Finset.image_mono p hK)
  have hbound := Finset.card_le_card hsub
  have htotal := Finset.card_le_card hboth
  have hcount := Finset.card_union_add_card_inter (R.image p) (K.image p)
  have hinjcard := Finset.card_image_of_injOn hinj
  have hparts := parts_card T L p hl il hp
  simp only [contribution, demand, parts] at hparts ⊢
  omega

end KSum

namespace KSum

section Levels
variable {α : Type} [AddCommGroup α] [LinearOrder α]

def lower (U : Finset α) (t : α) : α :=
  if h : (U.filter (· < t)).Nonempty then (U.filter (· < t)).max' h else 0

def width (U : Finset α) (t : α) : α := t - lower U t

theorem width_nonneg [IsOrderedAddMonoid α] (U : Finset α) {t : α} (ht : 0 ≤ t) :
    0 ≤ width U t := by
  rw [width, sub_nonneg]
  unfold lower
  split
  · rename_i hu
    exact le_of_lt (Finset.mem_filter.mp (Finset.max'_mem _ hu)).2
  · exact ht

theorem width_telescope (U : Finset α) {x : α} (hx : x ∈ U) :
    ∑ t ∈ U with t ≤ x, width U t = x := by
  suffices aux : ∀ D : Finset α, ∀ a ∈ U, D = U.filter (· ≤ a) →
      ∑ t ∈ D, width U t = a from aux _ x hx rfl
  intro D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro a ha he
    let Q := U.filter (· < a)
    have hna : a ∉ Q := by simp [Q]
    have hD : D = insert a Q := by
      rw [he]
      ext t
      simp only [Finset.mem_filter, Finset.mem_insert, Q]
      rcases lt_trichotomy t a with h | rfl | h
      · simp [h.le, h, h.ne]
      · simp [ha]
      · simp [h.not_ge, h.not_gt, h.ne']
    have hs : Q ⊂ D := by rw [hD]; exact Finset.ssubset_insert hna
    have hsmall : ∑ t ∈ Q, width U t = lower U a := by
      unfold lower
      split
      · rename_i hn
        let m := Q.max' hn
        have hm : m ∈ Q := Finset.max'_mem _ _
        apply ih Q hs m (Finset.mem_filter.mp hm).1
        ext t
        constructor
        · intro ht
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, Finset.le_max' Q t ht⟩
        · intro ht
          obtain ⟨htu,hle⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr
            ⟨htu, lt_of_le_of_lt hle (Finset.mem_filter.mp hm).2⟩
      · rename_i hn
        rw [Finset.not_nonempty_iff_eq_empty.mp (show ¬ Q.Nonempty from hn),
            Finset.sum_empty]
    rw [hD, Finset.sum_insert hna, hsmall, width, sub_add_cancel]

end Levels

variable {J : Type} [DecidableEq J]

def light {α : Type} [LinearOrder α] (S : Finset J) (w : J → α) (t : α) := S.filter (fun j => w j < t)

/-- One common set of layers prices every subset of the old forest. -/
theorem layer_sum (S : Finset J) (w : J → ℝ) (D : Finset J) (hD : D ⊆ S) :
    ∑ t ∈ S.image w, width (S.image w) t * ((D \ light S w t).card : ℝ) =
      ∑ j ∈ D, w j := by
  have he (t : ℝ) : D \ light S w t = D.filter (fun j => t ≤ w j) := by
    ext j
    by_cases hj : j ∈ D
    · simp [hj, light, hD hj]
    · simp [hj]
  calc
    _ = ∑ t ∈ S.image w, ∑ j ∈ D, if t ≤ w j then width (S.image w) t else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        rw [he, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.sum_filter]
        exact width_telescope _ (Finset.mem_image_of_mem w (hD hj))

end KSum

namespace KSum

variable {V : Type} [DecidableEq V]

/-- Quotienting the partition of L further by identifying all its parts
meeting K realizes an upper bound on how many extra merges were possible. -/
theorem block_rank_upper (T K : Finset V) (L Z : Finset (V × V)) (p : V → V)
    (hk : K ⊆ T) (hne : K.Nonempty) (hl : Physical.Forest (pairs V) L)
    (il : inside L T) (hp : induces L p) (hz : Physical.Forest (pairs V) Z)
    (iz : inside Z T) (hsub : ∀ e ∈ Z, e ∈ L ∨ (e.1 ∈ K ∧ e.2 ∈ K)) :
    Z.card ≤ L.card + (parts K p - 1) := by
  obtain ⟨v,hv⟩ := hne
  let q (x : V) := if p x ∈ K.image p then p v else p x
  have hvp := Finset.mem_image_of_mem p hv
  have hstep (j : V × V) (hj : j ∈ Z) : q j.1 = q j.2 := by
    rcases hsub j hj with hj | ⟨h₁,h₂⟩
    · have eq : p j.1 = p j.2 := (hp _ _).mpr
        (.tail .refl ⟨j, by simp [Physical.active, hj], Or.inl (Prod.eta _)⟩)
      simp only [q, eq]
    · simp only [q, Finset.mem_image_of_mem p h₁, Finset.mem_image_of_mem p h₂, ite_true]
  have lift {u v : V} (h : Physical.Reach (pairs V) Z u v) : q u = q v := by
    induction h with
    | refl => rfl
    | @tail a b _ step ih =>
      obtain ⟨j,hj,he⟩ := step
      have hs := hstep j (by simpa [Physical.active] using hj)
      change j = (a,b) ∨ j = (b,a) at he
      rcases he with rfl | rfl
      · exact ih.trans hs
      · exact ih.trans hs.symm
  obtain ⟨_, ⟨R,hR,rfl⟩,hr⟩ := Physical.forest_card_quota (pairs V) Z T hz iz
  have hsmall : (T.image q).card ≤ R.card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := R) (f := q))
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r,hr',hxr⟩ := hR.covers x hx
    exact Finset.mem_image.mpr ⟨r,hr',(lift hxr).symm⟩
  have hsub' : T.image p ⊆ T.image q ∪ K.image p := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    by_cases ha : p x ∈ K.image p
    · exact Finset.mem_union_right _ ha
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hx, by simp only [q, ite_eq_right ha]⟩)
  have hcommon : p v ∈ T.image q ∩ K.image p := Finset.mem_inter.mpr
    ⟨Finset.mem_image.mpr ⟨v,hk hv,by simp only [q,ite_eq_left hvp]⟩,hvp⟩
  have hpos : 0 < (T.image q ∩ K.image p).card := Finset.card_pos.mpr ⟨_,hcommon⟩
  have hun := Finset.card_union_add_card_inter (T.image q) (K.image p)
  have hbound := Finset.card_le_card hsub'
  have hpc := parts_card T L p hl il hp
  unfold parts at hpc ⊢
  omega

/-- Exact counting at one light threshold. No distinct-price assumption. -/
theorem heavy_exact (T K : Finset V) (k : ℕ)
    (S A D B L : Finset (V × V)) (p : V → V)
    (hk : K ⊆ T) (hne : K.Nonempty)
    (hf : Physical.Forest (pairs V) S) (hi : inside S T) (hc : S.card = T.card - k)
    (ia : inside A K) (hs : spans (pairs V) A K)
    (hD : D ⊆ S) (hB : B ⊆ A) (hd : Disjoint (S \ D) B)
    (hz : Physical.Forest (pairs V) ((S \ D) ∪ B)) (ht : ((S \ D) ∪ B).card = S.card)
    (hL : L ⊆ S) (hp : induces L p)
    (hscan : ((L \ D) ∪ B).card = S.card ∨
      (∀ u v, Physical.Reach (pairs V) (L ∪ A) u v →
        Physical.Reach (pairs V) ((L \ D) ∪ B) u v)) :
    (D \ L).card = contribution T k p K := by
  let Z := (L \ D) ∪ B
  have hl := hf.mono (pairs V) hL
  have il : inside L T := fun j hj => hi _ (hL hj)
  have hld : L \ D ⊆ S \ D := fun _ hj =>
    Finset.mem_sdiff.mpr ⟨hL (Finset.mem_sdiff.mp hj).1, (Finset.mem_sdiff.mp hj).2⟩
  have fz := hz.mono (pairs V) (Finset.union_subset_union hld (Finset.Subset.refl B))
  have step (e : V × V) (he : e ∈ Z) : e ∈ L ∨ (e.1 ∈ K ∧ e.2 ∈ K) :=
    (Finset.mem_union.mp he).imp (fun h => (Finset.mem_sdiff.mp h).1) (fun h => ia e (hB h))
  have iz : inside Z T := by
    intro e he
    rcases step e he with h | ⟨a,b⟩
    · exact il _ h
    · exact ⟨hk a, hk b⟩
  have heq : L.card + (D \ L).card = Z.card := by
    rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hD] at ht
    rw [show Z = (L \ D) ∪ B from rfl, Finset.card_union_of_disjoint (hd.mono_left hld)]
    have hcard := Finset.card_le_card hD
    have a := Finset.card_sdiff_add_card_inter L D
    have b := Finset.card_sdiff_add_card_inter D L
    rw [Finset.inter_comm] at b
    omega
  have hpc := parts_card T L p hl il hp
  have hdemand : L.card + demand T k p = S.card := by
    have hbound := Finset.card_le_card hL
    unfold demand
    omega
  have bound : Z.card ≤ S.card :=
    (Finset.card_le_card (Finset.union_subset_union hld (Finset.Subset.refl B))).trans_eq ht
  apply Nat.le_antisymm
  · have hu := block_rank_upper T K L Z p hk hne hl il hp fz iz step
    unfold contribution
    omega
  · rcases hscan with hfull | hsp
    · change Z.card = S.card at hfull
      unfold contribution
      omega
    · have lo := rank_cover T K k L Z p hk hl il hp fz iz
        (fun u v h => hsp u v (Physical.reach_mono _ Finset.subset_union_left h))
        (fun u hu v hv => hsp u v (Physical.reach_mono _ Finset.subset_union_right (hs u hu v hv)))
      omega

/-- Partitions indexed by the right endpoints of weight layers. -/
noncomputable def cut (S : Finset (V × V)) (w : V × V → ℝ) (t : ℝ) : V → V :=
  Kruskal.label (Kruskal.mergers (pairs V) (light S w t).toList)

theorem cut_induces (S : Finset (V × V)) (w : V × V → ℝ) (t : ℝ) :
    induces (light S w t) (cut S w t) := by
  intro u v
  simp only [cut, Kruskal.label_eq, Finset.toList_toFinset]

def refines (T : Finset V) (p q : V → V) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, p u = p v → q u = q v

theorem cut_refines (S : Finset (V × V)) (w : V × V → ℝ) (T : Finset V)
    {t u : ℝ} (htu : t ≤ u) : refines T (cut S w t) (cut S w u) := by
  intro x _ y _ h
  apply (cut_induces S w u x y).mpr
  have hsub : light S w t ⊆ light S w u := by
    intro j hj
    obtain ⟨hj,hlt⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj,lt_of_lt_of_le hlt htu⟩
  exact Physical.reach_mono _ hsub ((cut_induces S w t x y).mp h)

/-- Exact capped refund for any connected pool internal to K, even when
it contains cycles, loops, or IDs also occurring in the old forest. -/
theorem refund_exact (T K : Finset V) (k : ℕ)
    (S A : Finset (V × V)) (w : V × V → ℝ)
    (hk : K ⊆ T) (hne : K.Nonempty) (hf : Physical.Forest (pairs V) S)
    (hi : inside S T) (hc : S.card = T.card - k)
    (ia : inside A K) (hs : spans (pairs V) A K) :
    ∃ D B : Finset (V × V), D ⊆ S ∧ B ⊆ A ∧ Disjoint (S \ D) B ∧
      Physical.Forest (pairs V) ((S \ D) ∪ B) ∧ ((S \ D) ∪ B).card = S.card ∧
      (∀ t : ℝ, (D \ light S w t).card = contribution T k (cut S w t) K) ∧
      ∑ t ∈ S.image w, width (S.image w) t * (contribution T k (cut S w t) K : ℝ) =
        ∑ j ∈ D, w j := by
  have ih : inside A T := fun e he => ⟨hk (ia e he).1, hk (ia e he).2⟩
  obtain ⟨D,B,hD,hB,hd,hz,ht,hscan⟩ := greedy_base_lt T S A w hf hi ih
  have h (t : ℝ) : (D \ light S w t).card = contribution T k (cut S w t) K :=
    heavy_exact T K k S A D B (light S w t) (cut S w t) hk hne hf hi hc ia hs hD hB hd
      hz ht (Finset.filter_subset _ _) (cut_induces S w t) (hscan t)
  refine ⟨D,B,hD,hB,hd,hz,ht,h,?_⟩
  rw [← layer_sum S w D hD]
  exact Finset.sum_congr rfl fun t _ => by rw [h t]

theorem demand_total (T : Finset V) (k : ℕ)
    (S : Finset (V × V)) (w : V × V → ℝ)
    (hf : Physical.Forest (pairs V) S) (hi : inside S T) (hc : S.card = T.card - k) :
    ∑ t ∈ S.image w, width (S.image w) t * (demand T k (cut S w t) : ℝ) =
        ∑ j ∈ S, w j := by
  rw [← layer_sum S w S (Finset.Subset.refl S)]
  apply Finset.sum_congr rfl
  intro t _
  have hl : light S w t ⊆ S := Finset.filter_subset _ _
  have hp := parts_card T (light S w t) (cut S w t) (hf.mono _ hl)
    (fun e he => hi e (hl he)) (cut_induces S w t)
  rw [Finset.card_sdiff_of_subset hl]
  have eq : demand T k (cut S w t) = S.card - (light S w t).card := by
    unfold demand
    omega
  rw [eq]

end KSum
