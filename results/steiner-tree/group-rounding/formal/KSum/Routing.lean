import KSum.Relaxation

/-! A synchronous shortest-route computation on the physical input.
Each pass reads a frozen list of offers. For each orientation of each
edge ID, it appends at most one new offer, extending a cheapest prefix.
The first offer wins a tie. No vertex enumeration or decidability of
physical reachability is required by the program. -/

namespace KSum.Distance

variable {V E : Type}

abbrev Quote (E : Type) := ℚ × List E
abbrev Rows (V E : Type) := List (V × Quote E)

/-- Endpoint-ordered arcs, with the original physical edge IDs. -/
def arcs (G : Network V E) : List E → List (E × V × V)
  | [] => []
  | e :: es => (e, G.ends e) :: (e, (G.ends e).2, (G.ends e).1) :: arcs G es

theorem arcs_length (G : Network V E) (es : List E) :
    (arcs G es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [arcs, List.length_cons, ih]; omega

private theorem arc_iff (G : Network V E) (es : List E) (e : E) (u v : V) :
    (e,u,v) ∈ arcs G es ↔ e ∈ es ∧ (G.ends e = (u,v) ∨ G.ends e = (v,u)) := by
  induction es with
  | nil => simp [arcs]
  | cons d ds ih =>
    simp only [arcs, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, hu, hv⟩ | ⟨hd, he⟩)
      · exact ⟨Or.inl rfl, Or.inl h.symm⟩
      · exact ⟨Or.inl rfl, Or.inr (by rw [hu, hv])⟩
      · exact ⟨Or.inr hd, he⟩
    · rintro ⟨rfl | hd, he⟩
      · rcases he with h | h
        · exact Or.inl ⟨rfl, h.symm⟩
        · exact Or.inr (Or.inl ⟨rfl, by rw [h], by rw [h]⟩)
      · exact Or.inr (Or.inr ⟨hd, he⟩)

private def prefer (p : Quote E) : Option (Quote E) → Option (Quote E)
  | none => some p
  | some q => if p.1 ≤ q.1 then some p else some q

variable [DecidableEq V]

/-- Search one explicit table for a minimum-cost row at the indicated site. -/
def best (v : V) : Rows V E → Option (Quote E)
  | [] => none
  | (u,p) :: rows =>
    let tail := best v rows
    if v = u then prefer p tail else tail

private theorem best_mem {v : V} {rs : Rows V E} {q : Quote E} (h : best v rs = some q) :
    (v,q) ∈ rs := by
  induction rs with
  | nil => simp [best] at h
  | cons a rs ih =>
    obtain ⟨u,p⟩ := a
    by_cases hv : v = u
    · subst u
      simp only [best, ite_true] at h
      cases hb : best v rs with
      | none =>
        simp only [hb, prefer, Option.some.injEq] at h
        exact List.mem_cons.mpr (Or.inl (by rw [h]))
      | some r =>
        simp only [hb, prefer] at h
        split at h
        · exact List.mem_cons.mpr (Or.inl (by rw [Option.some.inj h]))
        · exact List.mem_cons.mpr (Or.inr (ih (hb.trans h)))
    · exact List.mem_cons.mpr (Or.inr (ih (by simpa [best, hv] using h)))

private theorem best_le {v : V} {rs : Rows V E} {p : Quote E} (h : (v,p) ∈ rs) :
    ∃ q, best v rs = some q ∧ q.1 ≤ p.1 := by
  induction rs with
  | nil => simp at h
  | cons a rs ih =>
    obtain ⟨u,r⟩ := a
    rcases List.mem_cons.mp h with he | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simp only [best, ite_true]
      cases best v rs with
      | none => exact ⟨_, rfl, le_rfl⟩
      | some q =>
        rw [prefer]
        split
        · exact ⟨_, rfl, le_rfl⟩
        · exact ⟨_, rfl, le_of_not_ge (by assumption)⟩
    · obtain ⟨q,hq,hle⟩ := ih hm
      simp only [best, hq]
      split
      · rw [prefer]
        split
        · exact ⟨_, rfl, le_trans (by assumption) hle⟩
        · exact ⟨_, rfl, hle⟩
      · exact ⟨_, rfl, hle⟩

/-- Every edge list is stored in reverse walk order, for constant-time extension. -/
def extend (price : E → ℚ) (rs : Rows V E) (a : E × V × V) : Option (V × Quote E) :=
  (best a.2.1 rs).map (fun p => (a.2.2, p.1 + price a.1, a.1 :: p.2))

def table (G : Network V E) (es : List E) (price : E → ℚ) (x : V) :
    ℕ → Rows V E
  | 0 => [(x, 0, [])]
  | n + 1 =>
    let rs := table G es price x n
    rs ++ (arcs G es).filterMap (extend price rs)

/-- After as many passes as there are input edge entries, return a
minimum price and its reversed list of edge IDs, or none if disconnected. -/
def shortest (G : Network V E) (es : List E) (price : E → ℚ) (x y : V) :
    Option (Quote E) :=
  best y (table G es price x es.length)

def distance (G : Network V E) (es : List E) (price : E → ℚ) (x y : V) :
    Option ℚ :=
  (shortest G es price x y).map Prod.fst

/-- Each pass makes exactly two lookup attempts per listed undirected edge,
each scanning a table whose size is bounded here. -/
theorem table_length (G : Network V E) (es : List E)
    (price : E → ℚ) (x : V) (n : ℕ) :
    (table G es price x n).length ≤ 1 + 2 * es.length * n := by
  induction n with
  | zero => simp [table]
  | succ n ih =>
    simp only [table, List.length_append, Nat.mul_succ, ← Nat.add_assoc]
    exact Nat.add_le_add ih ((List.length_filterMap_le _ _).trans (arcs_length _ _).le)

/-- A walk from x to its indicated endpoint, stored with its last edge first. -/
inductive Walk (G : Network V E) (x : V) : V → List E → Prop where
  | start : Walk G x x []
  | step {u v : V} {es : List E} {e : E} :
      Walk G x u es → (G.ends e = (u,v) ∨ G.ends e = (v,u)) → Walk G x v (e :: es)

/-- All intermediate offers are actual walks of at most one edge per pass.
The quoted price always counts traversals, before physical deduplication. -/
theorem table_spec {G : Network V E} {es : List E}
    {price : E → ℚ} {x y : V} {n : ℕ} {q : Quote E}
    (h : (y,q) ∈ table G es price x n) :
    Walk G x y q.2 ∧ q.2 ⊆ es ∧ q.2.length ≤ n ∧ q.1 = (q.2.map price).sum := by
  induction n generalizing y q with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact ⟨.start, List.nil_subset _, le_rfl, rfl⟩
  | succ n ih =>
    simp only [table, List.mem_append] at h
    rcases h with hold | hnew
    · obtain ⟨hw, hs, hlen, hc⟩ := ih hold
      exact ⟨hw, hs, Nat.le_succ_of_le hlen, hc⟩
    · obtain ⟨⟨e,u,v⟩, ha, he⟩ := List.mem_filterMap.mp hnew
      obtain ⟨he', hend⟩ := (arc_iff G es e u v).mp ha
      obtain ⟨p, hp, heq⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨hw, hs, hlen, hc⟩ := ih (best_mem hp)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨.step hw hend, List.cons_subset.mpr ⟨he', hs⟩, Nat.succ_le_succ hlen, ?_⟩
      simp [hc, add_comm]

theorem shortest_walk {G : Network V E} {es : List E}
    {price : E → ℚ} {x y : V} {q : Quote E}
    (h : shortest G es price x y = some q) :
    Walk G x y q.2 ∧ q.2 ⊆ es ∧ q.2.length ≤ es.length ∧ q.1 = (q.2.map price).sum :=
  table_spec (best_mem h)

variable [DecidableEq E]

omit [DecidableEq V] in
theorem Walk.reach {G : Network V E} {x y : V} {es : List E}
    (h : Walk G x y es) : Physical.Reach G es.toFinset x y := by
  induction h with
  | start => exact .refl
  | @step u v ws e _ ends ih =>
    rw [List.toFinset_cons]
    exact .tail (Physical.reach_mono G (Finset.subset_insert ..) ih)
      ⟨e, by simp [Physical.active], ends⟩

private theorem bill_walk_le {price : E → ℚ} (hp : ∀ e, 0 ≤ price e) (es : List E) :
    Physical.bill (fun e => (price e : ℝ)) es.toFinset ≤ ((es.map price).sum : ℝ) := by
  induction es with
  | nil => simp [Physical.bill]
  | cons e es ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons, Rat.cast_add]
    by_cases he : e ∈ es.toFinset
    · rw [Finset.insert_eq_of_mem he]
      exact ih.trans (le_add_of_nonneg_left (Rat.cast_nonneg.mpr (hp e)))
    · unfold Physical.bill at *
      rw [Finset.sum_insert he]
      exact add_le_add le_rfl ih

/-- A returned offer physically connects the requested endpoints. -/
theorem shortest_sound {G : Network V E} {es : List E}
    {price : E → ℚ} {x y : V} {q : Quote E}
    (hp : ∀ e, 0 ≤ price e) (h : shortest G es price x y = some q) :
    Physical.Reach G q.2.toFinset x y ∧
      Physical.bill (fun e => (price e : ℝ)) q.2.toFinset ≤ (q.1 : ℝ) := by
  obtain ⟨hw, _, _, hc⟩ := shortest_walk h
  exact ⟨hw.reach, hc.symm ▸ bill_walk_le hp _⟩

omit [DecidableEq V] in
/-- Delete any edge incident to y. The remaining graph still connects x
to y or to the other endpoint. This avoids charging a repeated edge in
an arbitrary reachability witness. -/
private theorem drop_last {G : Network V E} {F : Finset E} {x y : V}
    (h : Physical.Reach G F x y) :
    x = y ∨ ∃ e ∈ F, ∃ u, (G.ends e = (u,y) ∨ G.ends e = (y,u)) ∧
      (Physical.Reach G (F.erase e) x y ∨ Physical.Reach G (F.erase e) x u) := by
  rcases Network.incident G h with hxy | ⟨_, u, e, he, ends⟩
  · exact Or.inl hxy
  have hem : e ∈ F := by simpa [Physical.active] using he
  refine Or.inr ⟨e, hem, u, ends.symm, ?_⟩
  have hr : Physical.Reach G (insert e (F.erase e)) x y := by rwa [Finset.insert_erase hem]
  have cases' := Physical.reach_insert_cases G hr
  rcases ends with h₁ | h₂
  · rw [h₁] at cases'
    exact cases'.elim Or.inl (fun z => z.elim (fun w => Or.inl w.1) (fun w => Or.inr w.1))
  · rw [h₂] at cases'
    exact cases'.elim Or.inl (fun z => z.elim (fun w => Or.inr w.1) (fun w => Or.inl w.1))

omit [DecidableEq E] in
private theorem seed_row (G : Network V E) (es : List E) (price : E → ℚ)
    (x : V) (n : ℕ) : (x, 0, []) ∈ table G es price x n := by
  induction n with
  | zero => exact List.mem_singleton.mpr rfl
  | succ n ih => exact List.mem_append_left _ ih

omit [DecidableEq E] in
private theorem push_row {G : Network V E} {es : List E} {price : E → ℚ}
    {x y u : V} {n : ℕ} {e : E} {p : Quote E}
    (h : best u (table G es price x n) = some p)
    (he : e ∈ es) (ends : G.ends e = (u,y) ∨ G.ends e = (y,u)) :
    (y, p.1 + price e, e :: p.2) ∈ table G es price x (n + 1) := by
  apply List.mem_append_right
  refine List.mem_filterMap.mpr ⟨(e,u,y), (arc_iff G es e u y).mpr ⟨he, ends⟩, ?_⟩
  simp [extend, h]

/-- After n passes, every connection supported by at most n listed IDs
has a quote bounded by the sum of their *distinct* physical prices. -/
theorem table_covers {G : Network V E} {es : List E} {price : E → ℚ}
    {x y : V} {n : ℕ} {F : Finset E} (hp : ∀ e, 0 ≤ price e)
    (hf : F ⊆ es.toFinset) (hsize : F.card ≤ n) (hr : Physical.Reach G F x y) :
    ∃ q, best y (table G es price x n) = some q ∧
      (q.1 : ℝ) ≤ Physical.bill (fun e => (price e : ℝ)) F := by
  have seed (n : ℕ) (D : Finset E) :
      ∃ q, best x (table G es price x n) = some q ∧
        (q.1 : ℝ) ≤ Physical.bill (fun e => (price e : ℝ)) D := by
    obtain ⟨q, hq, hle⟩ := best_le (seed_row G es price x n)
    have hq0 : (q.1 : ℝ) ≤ 0 := by exact_mod_cast (show q.1 ≤ 0 from hle)
    exact ⟨q, hq, hq0.trans (Finset.sum_nonneg (fun e _ => Rat.cast_nonneg.mpr (hp e)))⟩
  induction n generalizing F y with
  | zero =>
    rcases drop_last hr with rfl | ⟨e, he, _⟩
    · exact seed _ _
    · have := Finset.card_erase_add_one he
      omega
  | succ n ih =>
    rcases drop_last hr with rfl | ⟨e, he, u, ends, hshort⟩
    · exact seed _ _
    have hsmaller : (F.erase e).card ≤ n := by
      have := Finset.card_erase_add_one he
      omega
    have sub := (Finset.erase_subset e F).trans hf
    have bill : Physical.bill (fun i => (price i : ℝ)) (F.erase e) + price e =
        Physical.bill (fun i => (price i : ℝ)) F := Finset.sum_erase_add _ _ he
    rw [← bill]
    rcases hshort with hy | hu
    · obtain ⟨p, hq, hc⟩ := ih sub hsmaller hy
      have hold : (y,p) ∈ table G es price x (n + 1) := List.mem_append_left _ (best_mem hq)
      obtain ⟨q,hq',hle⟩ := best_le hold
      exact ⟨q, hq', (Rat.cast_le.mpr hle).trans
        (hc.trans (le_add_of_nonneg_right (Rat.cast_nonneg.mpr (hp e))))⟩
    · obtain ⟨p, hq, hc⟩ := ih sub hsmaller hu
      have offer := push_row hq (List.mem_toFinset.mp (hf he)) ends
      obtain ⟨q,hq',hle⟩ := best_le offer
      refine ⟨q, hq', (Rat.cast_le.mpr hle).trans ?_⟩
      change ((p.1 + price e : ℚ) : ℝ) ≤ _
      rw [Rat.cast_add]
      exact add_le_add hc le_rfl

theorem shortest_complete_of_subset {G : Network V E} {es : List E}
    {price : E → ℚ} {x y : V} {F : Finset E}
    (hp : ∀ e, 0 ≤ price e) (hf : F ⊆ es.toFinset) (hr : Physical.Reach G F x y) :
    ∃ q, shortest G es price x y = some q ∧
      (q.1 : ℝ) ≤ Physical.bill (fun e => (price e : ℝ)) F :=
  table_covers hp hf ((Finset.card_le_card hf).trans (List.toFinset_card_le es)) hr

/-- Listing all IDs suffices. Repetitions in the input list are harmless. -/
theorem shortest_complete {G : Network V E} {es : List E}
    {price : E → ℚ} {x y : V} {F : Finset E}
    (hp : ∀ e, 0 ≤ price e) (all : ∀ e, e ∈ es) (hr : Physical.Reach G F x y) :
    ∃ q, shortest G es price x y = some q ∧
      (q.1 : ℝ) ≤ Physical.bill (fun e => (price e : ℝ)) F :=
  shortest_complete_of_subset hp (fun e _ => List.mem_toFinset.mpr (all e)) hr

/-- The quote equals the price of the returned physical support, and
no other support connecting x to y is cheaper. -/
theorem shortest_exact {G : Network V E} {es : List E}
    {price : E → ℚ} {x y : V} {q : Quote E}
    (hp : ∀ e, 0 ≤ price e) (all : ∀ e, e ∈ es)
    (h : shortest G es price x y = some q) :
    Physical.Reach G q.2.toFinset x y ∧
      Physical.bill (fun e => (price e : ℝ)) q.2.toFinset = (q.1 : ℝ) ∧
      ∀ F, Physical.Reach G F x y →
        (q.1 : ℝ) ≤ Physical.bill (fun e => (price e : ℝ)) F := by
  obtain ⟨hr, hc⟩ := shortest_sound hp h
  have minimal (F : Finset E) (hf : Physical.Reach G F x y) :
      (q.1 : ℝ) ≤ Physical.bill (fun e => (price e : ℝ)) F := by
    obtain ⟨r, hq, hle⟩ := shortest_complete hp all hf
    rw [Option.some.inj (h.symm.trans hq)]
    exact hle
  exact ⟨hr, le_antisymm hc (minimal _ hr), minimal⟩

theorem shortest_none_iff {G : Network V E} {es : List E}
    {price : E → ℚ} {x y : V} (hp : ∀ e, 0 ≤ price e) :
    shortest G es price x y = none ↔ ¬ Physical.Reach G es.toFinset x y := by
  constructor
  · intro h hr
    obtain ⟨_, hq, _⟩ := shortest_complete_of_subset hp (Finset.Subset.rfl (s := es.toFinset)) hr
    simp [h] at hq
  · intro h
    cases hq : shortest G es price x y with
    | none => rfl
    | some q =>
      obtain ⟨hw, hsub, _⟩ := shortest_walk hq
      apply (h (Physical.reach_mono G _ hw.reach)).elim
      intro e he
      exact List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp he))

theorem shortest_none_iff_unreachable {G : Network V E} {es : List E}
    {price : E → ℚ} {x y : V} (hp : ∀ e, 0 ≤ price e) (all : ∀ e, e ∈ es) :
    shortest G es price x y = none ↔ ¬ ∃ F, Physical.Reach G F x y := by
  rw [shortest_none_iff hp]
  constructor
  · rintro h ⟨F, hf⟩
    exact h (Physical.reach_mono G (fun e _ => List.mem_toFinset.mpr (all e)) hf)
  · exact fun h hr => h ⟨_, hr⟩

theorem distance_table (G : Network V E) (es : List E)
    (price : E → ℚ) (hp : ∀ e, 0 ≤ price e) (all : ∀ e, e ∈ es) :
    ∀ x y c, Normalize.Route G (fun e => (price e : ℝ)) x y c →
      ∃ q, distance G es price x y = some q ∧
        Normalize.Route G (fun e => (price e : ℝ)) x y (q : ℝ) ∧ (q : ℝ) ≤ c := by
  rintro x y c ⟨F,hr,hc⟩
  obtain ⟨q,hq,hle⟩ := shortest_complete hp all hr
  exact ⟨q.1, by simp [distance, hq], ⟨q.2.toFinset, shortest_sound hp hq⟩, hle.trans hc⟩

/-- Every entry consumed by the shape generator comes with an actual
support computed by the same shortest-route routine. -/
theorem distance_sound {G : Network V E} {es : List E}
    {price : E → ℚ} {x y : V} {q : ℚ} (hp : ∀ e, 0 ≤ price e)
    (h : distance G es price x y = some q) :
    ∃ ws, shortest G es price x y = some (q,ws) ∧
      Physical.Reach G ws.toFinset x y ∧
      Physical.bill (fun e => (price e : ℝ)) ws.toFinset ≤ (q : ℝ) := by
  obtain ⟨⟨c, ws⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ws, hr, shortest_sound hp hr⟩

end KSum.Distance

/- Executable recovery in the physical graph. Inputs are lists of edge IDs,
   not endpoints. The same ID may occur on several expanded witness paths.
   No enumeration of subsets or partitions occurs in the program. -/
namespace KSum.Decode

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable (G : Network V E)

/-- Count only components meeting the terminals. Component labels themselves
    may be nonterminals. -/
def count (T : Finset V) (pool : List E) : ℕ :=
  let m := Kruskal.mergers G pool
  (T.image (Kruskal.label m)).card

theorem quota_count (T : Finset V) (pool : List E) :
    Physical.Quota G pool.toFinset T (count G T pool) := by
  let p := Kruskal.label (Kruskal.mergers G pool)
  obtain ⟨R, hr⟩ := Physical.representatives_exist G pool.toFinset T
  have heq : T.image p = R.image p := by
    refine Finset.Subset.antisymm ?_ (Finset.image_subset_image hr.subset)
    intro y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hmem, hreach⟩ := hr.covers t ht
    exact Finset.mem_image.mpr ⟨r, hmem, ((Kruskal.label_eq G pool t r).mpr hreach).symm⟩
  have hinj : Set.InjOn p ↑R :=
    fun x hx y hy h => hr.separate x hx y hy ((Kruskal.label_eq G pool x y).mp h)
  refine ⟨R, hr, ?_⟩
  change R.card = (T.image p).card
  rw [heq, Finset.card_image_of_injOn hinj]

theorem quota_iff (T : Finset V) (pool : List E) (k : ℕ) :
    Physical.Quota G pool.toFinset T k ↔ count G T pool = k :=
  ⟨Physical.quota_unique G (quota_count G T pool),
    fun h => h ▸ quota_count G T pool⟩

omit [DecidableEq V] in
private theorem quota_antitone {A B : Finset E} {T : Finset V} {a b : ℕ}
    (hsub : A ⊆ B) (ha : Physical.Quota G A T a) (hb : Physical.Quota G B T b) :
    b ≤ a := by
  obtain ⟨R, hr, rfl⟩ := ha
  obtain ⟨S, hs, rfl⟩ := hb
  exact Physical.representative_card_le G G hr hs (fun {_ _} => Physical.reach_mono G hsub)

theorem count_antitone (T : Finset V) {A B : List E} (h : A.toFinset ⊆ B.toFinset) :
    count G T B ≤ count G T A :=
  quota_antitone G h (quota_count G T A) (quota_count G T B)

/-- An unreachable cap forces the scan to preserve every input connection.
    Deduplication makes the output format explicit even for duplicate IDs. -/
def spanning (pool : List E) : List E :=
  (Kruskal.scan G (pool.length + 1) [] pool).dedup

theorem spanning_spec (pool : List E) :
    let F := spanning G pool
    F.Nodup ∧ F.toFinset ⊆ pool.toFinset ∧ Physical.Forest G F.toFinset ∧
      ∀ u v, Physical.Reach G pool.toFinset u v → Physical.Reach G F.toFinset u v := by
  have hnil : Physical.Forest G ([] : List E).toFinset := by simp [Physical.Forest]
  obtain ⟨hs, _, hf, _, hconn⟩ :=
    Kruskal.scan_spec G (pool.length + 1) [] pool hnil (by simp)
  simp only [List.toFinset_nil, Finset.union_empty] at hf hconn
  have hlt := lt_of_le_of_lt
    ((Finset.card_le_card hs).trans (List.toFinset_card_le pool)) (Nat.lt_succ_self _)
  refine ⟨List.nodup_dedup _, ?_⟩
  simp only [spanning, List.toFinset_dedup]
  exact ⟨hs, hf, hconn.resolve_left (ne_of_lt hlt)⟩

/-- The fixed deletion worklist contains at most one entry per input ID. -/
theorem spanning_length_le (pool : List E) :
    (spanning G pool).length ≤ pool.toFinset.card := by
  obtain ⟨hn, hs, _⟩ := spanning_spec G pool
  rw [← List.toFinset_card_of_nodup hn]
  exact Finset.card_le_card hs

theorem spanning_count (T : Finset V) (pool : List E) :
    count G T (spanning G pool) = count G T pool := by
  obtain ⟨_, hs, _, lift⟩ := spanning_spec G pool
  refine le_antisymm ?_ (count_antitone G T hs)
  obtain ⟨R, hr, hrc⟩ := quota_count G T pool
  obtain ⟨S, hu, hsc⟩ := quota_count G T (spanning G pool)
  rw [← hrc, ← hsc]
  exact Physical.representative_card_le G G hr hu (fun {_ _} => lift _ _)

/-- Remove every occurrence of an ID. -/
def without (e : E) (l : List E) : List E :=
  l.filter (fun i => decide (i ≠ e))

omit [DecidableEq V] in
theorem without_set (e : E) (l : List E) :
    (without e l).toFinset = l.toFinset.erase e := by
  ext i
  simp [without, and_comm]

/-- One reverse-delete pass over a fixed worklist. An edge whose deletion
    would exceed the quota stays indispensable after any further deletions. -/
def trim (T : Finset V) (k : ℕ) : List E → List E → List E
  | [], active => active
  | e :: todo, active =>
    let next := without e active
    if count G T next ≤ k then trim T k todo next else trim T k todo active

theorem trim_spec (T : Finset V) (k : ℕ) (todo active : List E) (hnd : active.Nodup)
    (hc : count G T active ≤ k) :
    let F := trim G T k todo active
    F.Nodup ∧ F.toFinset ⊆ active.toFinset ∧ count G T F ≤ k ∧
      ∀ e ∈ todo, e ∈ F.toFinset → k < count G T (without e F) := by
  induction todo generalizing active with
  | nil => exact ⟨hnd, Finset.Subset.refl _, hc, fun _ h => (List.not_mem_nil h).elim⟩
  | cons e todo ih =>
    simp only [trim]
    split
    · rename_i ht
      obtain ⟨hn, hs, hb, hcrit⟩ := ih (without e active) (hnd.filter _) ht
      rw [without_set] at hs
      refine ⟨hn, hs.trans (Finset.erase_subset ..), hb, ?_⟩
      intro i hi hmem
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (Finset.notMem_erase _ _ (hs hmem)).elim
      · exact hcrit i hi hmem
    · rename_i ht
      obtain ⟨hn, hs, hb, hcrit⟩ := ih active hnd hc
      refine ⟨hn, hs, hb, ?_⟩
      intro i hi hmem
      rcases List.mem_cons.mp hi with rfl | hi
      · refine lt_of_lt_of_le (lt_of_not_ge ht) (count_antitone G T ?_)
        rw [without_set, without_set]
        exact Finset.erase_subset_erase _ hs
      · exact hcrit i hi hmem

/-- A successful return is an inclusion-minimal physical solution.
    In particular, no paid edge is stranded in a terminal-free component. -/
structure Output (T : Finset V) (k : ℕ) (pool F : List E) : Prop where
  nodup : F.Nodup
  subset : F.toFinset ⊆ pool.toFinset
  forest : Physical.Forest G F.toFinset
  quota : Physical.Quota G F.toFinset T k
  minimal : ∀ X ⊆ F.toFinset, ∀ r ≤ k, Physical.Quota G X T r → X = F.toFinset

/-- The core decoder is total even on disconnected graphs. Its rejection
    refers to the supplied edge pool, which need not be the whole graph. -/
def recover (T : Finset V) (k : ℕ) (pool : List E) : Option (List E) :=
  if k ≤ T.card ∧ count G T pool ≤ k then
    let F := spanning G pool
    some (trim G T k F F)
  else none

theorem recover_sound {T : Finset V} {k : ℕ} {pool F : List E}
    (hout : recover G T k pool = some F) : Output G T k pool F := by
  unfold recover at hout
  split at hout
  · rename_i h
    have hstart := (spanning_count G T pool).le.trans h.2
    obtain ⟨hn, hs, hf, _⟩ := spanning_spec G pool
    obtain ⟨hn', hs', hc, hi⟩ :=
      trim_spec G T k (spanning G pool) (spanning G pool) hn hstart
    have he : trim G T k (spanning G pool) (spanning G pool) = F :=
      Option.some.inj hout
    rw [he] at hn' hs' hc hi
    have hmin (X : Finset E) (hx : X ⊆ F.toFinset) (r : ℕ) (hr : r ≤ k)
        (hq : Physical.Quota G X T r) : X = F.toFinset := by
      refine Finset.Subset.antisymm hx ?_
      intro e he'
      by_contra hnmem
      have hsub : X ⊆ (without e F).toFinset := by
        rw [without_set]
        exact Finset.subset_erase.mpr ⟨hx, hnmem⟩
      have hbad := hi e (List.mem_toFinset.mp (hs' he')) he'
      exact (not_lt_of_ge ((quota_antitone G hsub hq (quota_count G T _)).trans hr)) hbad
    obtain ⟨X, hx, hq⟩ := Physical.quota_subset G h.1 ⟨_, hc, quota_count G T F⟩
    rw [hmin X hx k le_rfl hq] at hq
    exact ⟨hn', hs'.trans hs, hf.mono G hs', hq, hmin⟩
  · contradiction

theorem recover_complete (T : Finset V) (k : ℕ) (pool : List E)
    (hk : k ≤ T.card) (hp : ∃ r ≤ k, Physical.Quota G pool.toFinset T r) :
    ∃ F, recover G T k pool = some F ∧ Output G T k pool F := by
  obtain ⟨r, hr, hq⟩ := hp
  have hc := ((quota_iff G T pool r).mp hq).le.trans hr
  let B := spanning G pool
  have h : recover G T k pool = some (trim G T k B B) := by
    simp only [recover, hk, hc, and_self, ite_true, B]
  exact ⟨_, h, recover_sound G h⟩

/-- Rejection is equivalent to impossibility even if cycles are permitted
    in a proposed solution. -/
theorem recover_none_iff (T : Finset V) (k : ℕ) (pool : List E) :
    recover G T k pool = none ↔ ¬ ∃ X ⊆ pool.toFinset, Physical.Quota G X T k := by
  constructor
  · rintro hn ⟨X, hx, hq⟩
    have hc := quota_antitone G hx hq (quota_count G T pool)
    obtain ⟨R, hr, hrc⟩ := hq
    have hk : k ≤ T.card := hrc ▸ Finset.card_le_card hr.subset
    obtain ⟨F, hout, _⟩ := recover_complete G T k pool hk ⟨_, hc, quota_count G T pool⟩
    rw [hn] at hout
    contradiction
  · intro h
    cases he : recover G T k pool with
    | none => rfl
    | some F =>
      have hf := recover_sound G he
      exact (h ⟨F.toFinset, hf.subset, hf.quota⟩).elim

omit [DecidableEq V] in
theorem Output.bill_le {T : Finset V} {k : ℕ} {pool F : List E}
    (h : Output G T k pool F) (price : E → ℝ) (hp : ∀ e ∈ pool.toFinset, 0 ≤ price e) :
    Physical.bill price F.toFinset ≤ Physical.bill price pool.toFinset :=
  Finset.sum_le_sum_of_subset_of_nonneg h.subset (fun e he _ => hp e he)

omit [DecidableEq V] in
theorem Output.length_le {T : Finset V} {k : ℕ} {pool F : List E}
    (h : Output G T k pool F) : F.length ≤ pool.length := by
  rw [← List.toFinset_card_of_nodup h.nodup]
  exact (Finset.card_le_card h.subset).trans (List.toFinset_card_le pool)

/- Checked entry point for an explicitly listed graph. No universal list
   of unobserved values of the vertex or edge ID types is required. -/

/-- The listed graph may have isolated vertices, loops, and parallel edges.
    The terminal set and every purchased ID must belong to that graph. -/
abbrev Valid (vertices : List V) (edges : List E) (T : Finset V) (pool : List E) : Prop :=
  T ⊆ vertices.toFinset ∧ pool.toFinset ⊆ edges.toFinset ∧
    ∀ e ∈ edges.toFinset, (G.ends e).1 ∈ vertices.toFinset ∧ (G.ends e).2 ∈ vertices.toFinset

inductive Result (E : Type)
  | malformed
  | infeasible
  | selected (forest : List E)
  deriving DecidableEq, Repr

/-- A malformed graph is distinguished from an infeasible quota. Supply
    the full edge list also as the pool for a whole-graph feasibility test. -/
def checked (vertices : List V) (edges : List E) (T : Finset V) (k : ℕ) (pool : List E) :
    Result E :=
  if Valid G vertices edges T pool then
    match recover G T k pool with
    | none => .infeasible
    | some F => .selected F
  else .malformed

theorem checked_spec (vertices : List V) (edges : List E) (T : Finset V) (k : ℕ)
    (pool : List E) :
    match checked G vertices edges T k pool with
    | .malformed => ¬ Valid G vertices edges T pool
    | .infeasible => Valid G vertices edges T pool ∧
        ¬ ∃ X ⊆ pool.toFinset, Physical.Quota G X T k
    | .selected F => Valid G vertices edges T pool ∧ Output G T k pool F := by
  by_cases hv : Valid G vertices edges T pool
  · rw [checked, ite_eq_left hv]
    cases he : recover G T k pool with
    | none => exact ⟨hv, (recover_none_iff G T k pool).mp he⟩
    | some F => exact ⟨hv, recover_sound G he⟩
  · rw [checked, ite_eq_right hv]
    exact hv

theorem checked_complete (vertices : List V) (edges : List E) (T : Finset V) (k : ℕ)
    (pool : List E) (hv : Valid G vertices edges T pool)
    (hk : k ≤ T.card) (hp : ∃ r ≤ k, Physical.Quota G pool.toFinset T r) :
    ∃ F, checked G vertices edges T k pool = .selected F ∧ Output G T k pool F := by
  obtain ⟨F, he, hf⟩ := recover_complete G T k pool hk hp
  exact ⟨F, by rw [checked, ite_eq_left hv, he], hf⟩

theorem checked_infeasible_iff (vertices : List V) (edges : List E) (T : Finset V) (k : ℕ)
    (pool : List E) (hv : Valid G vertices edges T pool) :
    checked G vertices edges T k pool = .infeasible ↔
      ¬ ∃ X ⊆ pool.toFinset, Physical.Quota G X T k := by
  rw [← recover_none_iff G T k pool, checked, ite_eq_left hv]
  cases recover G T k pool <;> simp

/- Connection to the routed witness state. Paths need not be simple,
   disjoint or free of terminals belonging to other abstract components. -/

/-- Expand all witness supports and deduplicate by physical ID. -/
def expanded (S : List (V × V)) (paths : V × V → List E) : List E :=
  (S.flatMap paths).dedup

theorem expanded_set (S : List (V × V)) (paths : V × V → List E) :
    (expanded S paths).toFinset = S.toFinset.biUnion (fun j => (paths j).toFinset) := by
  ext e
  simp [expanded, List.mem_flatMap]

def expandRecover (T : Finset V) (k : ℕ) (S : List (V × V)) (paths : V × V → List E) :
    Option (List E) :=
  recover G T k (expanded S paths)

/-- The abstract count is exact. Physical coincidences can only decrease
    the component count before the decoder cuts the physical forest. -/
theorem expand_complete (T : Finset V) (k : ℕ) (S : List (V × V)) (paths : V × V → List E)
    (hk : k ≤ T.card) (hf : Physical.Forest (pairs V) S.toFinset)
    (hi : inside S.toFinset T) (hc : S.toFinset.card = T.card - k)
    (hr : routed G S.toFinset (fun j => (paths j).toFinset)) :
    ∃ F, expandRecover G T k S paths = some F ∧ Output G T k (expanded S paths) F := by
  have lift (j : V × V) (hj : j ∈ S.toFinset) :
      Physical.Reach G (expanded S paths).toFinset j.1 j.2 := by
    refine Physical.reach_mono G ?_ (hr j hj)
    rw [expanded_set]
    exact fun _ he => Finset.mem_biUnion.mpr ⟨j, hj, he⟩
  obtain ⟨r, ⟨R, hR, hRc⟩, hsize⟩ :=
    Physical.forest_card_quota (pairs V) S.toFinset T hf hi
  obtain ⟨U, hU⟩ := Physical.representatives_exist G (expanded S paths).toFinset T
  have hu := Physical.representative_card_le (pairs V) G hR hU
    (fun {_ _} h => Physical.lift_witness_reach G (pairs V) (S := S.toFinset) lift h)
  exact recover_complete G T k _ hk ⟨U.card, by omega, U, hU, rfl⟩

/-- The invoice before trimming charges each active physical ID once,
    even when several witnesses use that ID. -/
theorem expanded_billed (S : List (V × V)) (paths : V × V → List E)
    (edges : Finset E) (price : E → ℝ) (hsub : (expanded S paths).toFinset ⊆ edges) :
    Physical.bill price (expanded S paths).toFinset =
      billed edges price (tags S.toFinset (fun j => (paths j).toFinset)) := by
  let users := tags S.toFinset (fun j => (paths j).toFinset)
  have heq : edges.filter (fun e => (users e).Nonempty) = (expanded S paths).toFinset := by
    ext e
    rw [Finset.mem_filter]
    have hiff : (users e).Nonempty ↔ e ∈ (expanded S paths).toFinset := by
      rw [expanded_set]
      simp only [users, tags, Finset.Nonempty, Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun h => hiff.mp h.2, fun h => ⟨hsub h, hiff.mpr h⟩⟩
  unfold Physical.bill billed
  rw [← Finset.sum_filter, heq]

theorem expand_bill {T : Finset V} {k : ℕ} {S : List (V × V)} {paths : V × V → List E}
    {F : List E} (hout : expandRecover G T k S paths = some F)
    (edges : Finset E) (price : E → ℝ) (hsub : (expanded S paths).toFinset ⊆ edges)
    (hp : ∀ e ∈ edges, 0 ≤ price e) :
    Physical.bill price F.toFinset ≤
      billed edges price (tags S.toFinset (fun j => (paths j).toFinset)) := by
  rw [← expanded_billed S paths edges price hsub]
  exact Output.bill_le G (recover_sound G hout) price (fun e he => hp e (hsub he))

/-- Directly usable with a bound on the sum of the current witness shares. -/
theorem expand_share {T : Finset V} {k : ℕ} {S : List (V × V)} {paths : V × V → List E}
    {F : List E} (hout : expandRecover G T k S paths = some F)
    (edges : Finset E) (price : E → ℝ) (hsub : (expanded S paths).toFinset ⊆ edges)
    (hp : ∀ e ∈ edges, 0 ≤ price e) :
    Physical.bill price F.toFinset ≤
      ∑ j ∈ S.toFinset, share edges price (tags S.toFinset (fun j => (paths j).toFinset)) j := by
  rw [sum_share edges price (tags S.toFinset (fun j => (paths j).toFinset)) S.toFinset
    (fun _ _ => Finset.filter_subset _ _)]
  exact expand_bill G hout edges price hsub hp

theorem expand_potential {T : Finset V} {k : ℕ} {S : List (V × V)} {paths : V × V → List E}
    {F : List E} (hout : expandRecover G T k S paths = some F)
    (edges : Finset E) (price : E → ℝ) (hsub : (expanded S paths).toFinset ⊆ edges)
    (hp : ∀ e ∈ edges, 0 ≤ price e) :
    Physical.bill price F.toFinset ≤
      potential edges price (tags S.toFinset (fun j => (paths j).toFinset)) :=
  (expand_bill G hout edges price hsub hp).trans (billed_le_potential _ _ _ hp)

end KSum.Decode
