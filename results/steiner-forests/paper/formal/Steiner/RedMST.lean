import Steiner.Balance

/-!
# Exchange tests for minimum spanning trees on physical IDs

The implementation works on explicit lists. The structural arguments here
use finsets, with neither simplicity nor any sign condition on the costs.
-/

namespace KSum.ExactMST
open Physical

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable {G : Network V E} {T : Finset V} {F S H U : Finset E} {a b : E}

def Inside (G : Network V E) (T : Finset V) (U : Finset E) : Prop :=
  ∀ e ∈ U, (G.ends e).1 ∈ T ∧ (G.ends e).2 ∈ T

omit [DecidableEq V] [DecidableEq E] in
theorem Inside.subset (hu : Inside G T U) (hf : F ⊆ U) : Inside G T F :=
  fun e he => hu e (hf he)

omit [DecidableEq E] in
theorem Inside.nodes (hf : Inside G T F) : Balanced.nodes G F ⊆ T := by
  intro v hv
  obtain ⟨e, he, hend⟩ := Finset.mem_biUnion.mp hv
  rcases Finset.mem_insert.mp hend with rfl | hs
  · exact (hf e he).1
  · rw [Finset.mem_singleton.mp hs]
    exact (hf e he).2

theorem tree_inside (hf : Balanced.Tree G T F) : Inside G T F := by
  intro e he
  exact ⟨hf.2.1 (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩),
    hf.2.1 (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩)⟩

omit [DecidableEq V] in
theorem edge_reach (G : Network V E) (he : a ∈ F) :
    Reach G F (G.ends a).1 (G.ends a).2 :=
  .tail .refl ⟨a, by simp [active, he], Or.inl rfl⟩

omit [DecidableEq V] in
private theorem reverse {u v : V} (h : Reach G F u v) : Reach G F v u := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact G.compose (.tail .refl (G.adj_symm hs)) ih

theorem tree_card (ht : T.Nonempty) (hf : Balanced.Tree G T F) :
    F.card = T.card - 1 := by
  obtain ⟨o, ho⟩ := ht
  have hq : Quota G F T 1 := by
    refine ⟨{o}, ⟨Finset.singleton_subset_iff.mpr ho, ?_, ?_⟩, Finset.card_singleton _⟩
    · exact fun t h => ⟨o, Finset.mem_singleton_self _, hf.2.2 _ h _ ho⟩
    · intro x hx y hy _
      exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
  obtain ⟨r, hr, hc⟩ := forest_card_quota G F T hf.1 (tree_inside hf)
  have := quota_unique G hr hq
  omega

theorem tree_of_card (ht : T.Nonempty) (hf : Forest G F) (hi : Inside G T F)
    (hc : F.card = T.card - 1) : Balanced.Tree G T F := by
  obtain ⟨r, ⟨R, hr, hs⟩, he⟩ := forest_card_quota G F T hf hi
  have ht' := Finset.card_pos.mpr ht
  have hr' : R.card = 1 := by omega
  obtain ⟨o,rfl⟩ := Finset.card_eq_one.mp hr'
  refine ⟨hf, hi.nodes, ?_⟩
  intro u hu v hv
  obtain ⟨x,hx,hux⟩ := hr.covers u hu
  obtain ⟨y,hy,hvy⟩ := hr.covers v hv
  rw [Finset.mem_singleton.mp hx] at hux
  rw [Finset.mem_singleton.mp hy] at hvy
  exact G.compose hux (reverse hvy)

omit [DecidableEq V] in
theorem swap_card (ha : a ∈ F) (hb : b ∉ F) :
    (insert b (F.erase a)).card = F.card := by
  have hn : b ∉ F.erase a := fun h => hb (Finset.mem_erase.mp h).2
  rw [Finset.card_insert_of_notMem hn, Finset.card_erase_of_mem ha]
  have := Finset.card_pos.mpr ⟨a,ha⟩
  omega

omit [DecidableEq V] in
theorem swap_sum (w : E → ℚ) (ha : a ∈ F) (hb : b ∉ F) :
    (∑ e ∈ insert b (F.erase a), w e) = (∑ e ∈ F, w e) - w a + w b := by
  have hn : b ∉ F.erase a := fun h => hb (Finset.mem_erase.mp h).2
  rw [Finset.sum_insert hn]
  linarith only [Finset.add_sum_erase F w ha]

theorem swap_tree (ht : T.Nonempty) (hf : Balanced.Tree G T F) (ha : a ∈ F)
    (hb : b ∉ F) (hend : (G.ends b).1 ∈ T ∧ (G.ends b).2 ∈ T)
    (hsep : ¬ Reach G (F.erase a) (G.ends b).1 (G.ends b).2) :
    Balanced.Tree G T (insert b (F.erase a)) := by
  have hn : b ∉ F.erase a := fun h => hb (Finset.mem_erase.mp h).2
  refine tree_of_card ht ((forest_insert_iff G hn).mpr
    ⟨hf.1.mono G (Finset.erase_subset ..), hsep⟩) ?_ ((swap_card ha hb).trans (tree_card ht hf))
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact hend
  · exact tree_inside hf i (Finset.mem_erase.mp hi).2

omit [DecidableEq V] in
private theorem extend (hf : Forest G F) (hi : Inside G T (insert b F))
    (hs : Forest G S) (hu : S ⊆ insert b F) (n : ℕ) (hn : F.card ≤ S.card + n) :
    ∃ H, S ⊆ H ∧ H ⊆ insert b F ∧ Forest G H ∧ F.card ≤ H.card := by
  induction n generalizing S with
  | zero => exact ⟨S, Finset.Subset.rfl, hu, hs, by omega⟩
  | succ n ih =>
    by_cases h : F.card ≤ S.card
    · exact ⟨S, Finset.Subset.rfl, hu, hs, h⟩
    obtain ⟨e,he,hen,het⟩ := forest_augment G hs hf (hi.subset hu)
      (hi.subset (Finset.subset_insert ..)) (Nat.lt_of_not_ge h)
    have hu' : insert e S ⊆ insert b F :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_of_mem he, hu⟩
    obtain ⟨H,hS,hH,hf',hh⟩ := ih het hu' (by rw [Finset.card_insert_of_notMem hen]; omega)
    exact ⟨H, (Finset.subset_insert ..).trans hS, hH, hf', hh⟩

/-- If a protected subforest does not connect the ends of a new edge,
the old tree admits an exchange deleting an unprotected ID. -/
theorem removable (hf : Balanced.Tree G T F) (hs : S ⊆ F)
    (hb : b ∉ F) (hend : (G.ends b).1 ∈ T ∧ (G.ends b).2 ∈ T)
    (hsep : ¬ Reach G S (G.ends b).1 (G.ends b).2) :
    ∃ a ∈ F, a ∉ S ∧ ¬ Reach G (F.erase a) (G.ends b).1 (G.ends b).2 := by
  have hi : Inside G T (insert b F) := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hend
    · exact tree_inside hf e he
  have hseed : Forest G (insert b S) :=
    (forest_insert_iff G (fun h => hb (hs h))).mpr ⟨hf.1.mono G hs, hsep⟩
  obtain ⟨H,hS,hH,hforest,hc⟩ := extend hf.1 hi hseed
    (Finset.insert_subset_insert _ hs) F.card (by omega)
  have hn : ¬ F ⊆ H := by
    intro h
    have hsub : insert b F ⊆ H :=
      Finset.insert_subset_iff.mpr ⟨hS (Finset.mem_insert_self ..), h⟩
    exact ((forest_insert_iff G hb).mp (hforest.mono G hsub)).2
      (hf.2.2 _ hend.1 _ hend.2)
  obtain ⟨a,ha,han⟩ := Finset.not_subset.mp hn
  have heq : H = insert b (F.erase a) := by
    apply Finset.eq_of_subset_of_card_le _ ((swap_card ha hb).le.trans hc)
    intro e he
    rcases Finset.mem_insert.mp (hH he) with rfl | he'
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun h => han (h ▸ he), he'⟩)
  rw [heq] at hforest
  exact ⟨a, ha, fun h => han (hS (Finset.mem_insert_of_mem h)),
    ((forest_insert_iff G (fun h => hb (Finset.mem_erase.mp h).2)).mp hforest).2⟩

end KSum.ExactMST

/-! Local optimality and one-step changes in color count. -/
namespace KSum.ExactMST
open Physical
variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable {G : Network V E} {T : Finset V} {F H U : Finset E} {w : E → ℚ}

def Local (G : Network V E) (U : Finset E) (w : E → ℚ) (F : Finset E) :=
  ∀ a ∈ F, ∀ b ∈ U, b ∉ F → ¬ Reach G (F.erase a) (G.ends b).1 (G.ends b).2 → w a ≤ w b

def Minimum (G : Network V E) (T : Finset V) (U : Finset E) (w : E → ℚ) (F : Finset E) :=
  ∀ H ⊆ U, Balanced.Tree G T H → (∑ e ∈ F, w e) ≤ ∑ e ∈ H, w e

/-- Protect the old edges whose ends are still connected after deleting
the designated edge from the other tree. -/
private theorem symmetric_swap {b : E} (hf : Balanced.Tree G T F)
    (hh : Balanced.Tree G T H) (hb : b ∈ H) (hbn : b ∉ F) :
    ∃ a ∈ F, a ∉ H ∧ ¬ Reach G (F.erase a) (G.ends b).1 (G.ends b).2 ∧
      ¬ Reach G (H.erase b) (G.ends a).1 (G.ends a).2 := by
  classical
  let S := F.filter (fun e => Reach G (H.erase b) (G.ends e).1 (G.ends e).2)
  have hsep : ¬ Reach G S (G.ends b).1 (G.ends b).2 := by
    intro hr
    exact hh.1 b hb (lift_witness_reach G G (fun _ h => (Finset.mem_filter.mp h).2) hr)
  obtain ⟨a,ha,han,h⟩ :=
    removable hf (Finset.filter_subset _ _) hbn (tree_inside hh b hb) hsep
  have hsep' : ¬ Reach G (H.erase b) (G.ends a).1 (G.ends a).2 :=
    fun h => han (Finset.mem_filter.mpr ⟨ha,h⟩)
  refine ⟨a, ha, ?_, h, hsep'⟩
  exact fun m => hsep' (edge_reach G (Finset.mem_erase.mpr ⟨fun he => hbn (he ▸ ha), m⟩))

private theorem local_compare (ht : T.Nonempty) (hf : Balanced.Tree G T F)
    (hlocal : Local G U w F) (hfu : F ⊆ U) (hh : Balanced.Tree G T H) (hhu : H ⊆ U)
    (n : ℕ) (hn : (H \ F).card ≤ n) :
    (∑ e ∈ F, w e) ≤ ∑ e ∈ H, w e := by
  induction n generalizing H with
  | zero =>
    have hsub : H ⊆ F :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn))
    have he := Finset.eq_of_subset_of_card_le hsub
      ((tree_card ht hf).trans (tree_card ht hh).symm).le
    rw [he]
  | succ n ih =>
    by_cases hsub : H ⊆ F
    · have he := Finset.eq_of_subset_of_card_le hsub
        ((tree_card ht hf).trans (tree_card ht hh).symm).le
      rw [he]
    obtain ⟨b,hb,hbn⟩ := Finset.not_subset.mp hsub
    obtain ⟨a,ha,han,hsep,hsep'⟩ := symmetric_swap hf hh hb hbn
    have hcost := hlocal a ha b (hhu hb) hbn hsep
    have ht' := swap_tree ht hh hb han (tree_inside hf a ha) hsep'
    have hsub' : insert a (H.erase b) ⊆ U :=
      Finset.insert_subset_iff.mpr ⟨hfu ha, (Finset.erase_subset ..).trans hhu⟩
    have hdecr : (insert a (H.erase b) \ F).card ≤ n := by
      have he : insert a (H.erase b) \ F = (H \ F).erase b := by
        ext e
        by_cases he : e = a
        · simp [he,ha]
        · simp [he,and_assoc]
      rw [he, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hb,hbn⟩)]
      omega
    have hle := ih ht' hsub' hdecr
    rw [swap_sum w hb han] at hle
    linarith only [hcost, hle]

theorem Local.minimum (ht : T.Nonempty) (hf : Balanced.Tree G T F) (hfu : F ⊆ U)
    (hl : Local G U w F) : Minimum G T U w F :=
  fun _ hhu hh => local_compare ht hf hl hfu hh hhu _ le_rfl

theorem Minimum.local_test (ht : T.Nonempty) (hi : Inside G T U) (hf : Balanced.Tree G T F)
    (hfu : F ⊆ U) (hm : Minimum G T U w F) : Local G U w F := by
  intro a ha b hb hbn hsep
  have hsub : insert b (F.erase a) ⊆ U :=
    Finset.insert_subset_iff.mpr ⟨hb, (Finset.erase_subset ..).trans hfu⟩
  have hc := hm _ hsub (swap_tree ht hf ha hbn (hi b hb) hsep)
  rw [swap_sum w ha hbn] at hc
  linarith only [hc]

/-- Whenever the other tree contains more IDs of one color, a single
exchange increases that color count in the current tree. -/
theorem more_color (hf : Balanced.Tree G T F) (hh : Balanced.Tree G T H)
    (P : E → Prop) [DecidablePred P] (hc : (F.filter P).card < (H.filter P).card) :
    ∃ a ∈ F, ∃ b ∈ H, ¬ P a ∧ P b ∧ b ∉ F ∧
      ¬ Reach G (F.erase a) (G.ends b).1 (G.ends b).2 := by
  have hs := Finset.filter_subset P F
  have ht := Finset.filter_subset P H
  obtain ⟨b,hb,hbn,hforest⟩ := forest_augment G (hf.1.mono G hs) (hh.1.mono G ht)
    ((tree_inside hf).subset hs) ((tree_inside hh).subset ht) hc
  have hp := (Finset.mem_filter.mp hb).2
  have hn : b ∉ F := fun h => hbn (Finset.mem_filter.mpr ⟨h,hp⟩)
  have hsep := ((forest_insert_iff G hbn).mp hforest).2
  obtain ⟨a,ha,han,hswap⟩ := removable hf hs hn (tree_inside hh _ (ht hb)) hsep
  exact ⟨a,ha,b,ht hb,fun h => han (Finset.mem_filter.mpr ⟨ha,h⟩),hp,hn,hswap⟩

end KSum.ExactMST

/-! One ordinary Kruskal run starts the parametric sweep. -/
namespace KSum.ExactMST
open Physical

variable {V E : Type} [DecidableEq V] [DecidableEq E]

def count (red : E → Bool) (F : Finset E) := (F.filter fun e => red e).card

def price (red : E → Bool) (cost : E → ℚ) (t : ℚ) (e : E) :=
  cost e + if red e then t else 0

omit [DecidableEq E] in
theorem price_sum (red : E → Bool) (cost : E → ℚ) (t : ℚ) (F : Finset E) :
    (∑ e ∈ F, price red cost t e) = (∑ e ∈ F, cost e) + count red F * t := by
  simp only [price, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, count]

def radius (cost : E → ℚ) : List E → ℚ
  | [] => 0
  | e :: es => max |cost e| (radius cost es)

def start (es : List E) (cost : E → ℚ) : ℚ := -(2 * radius cost es + 1)

omit [DecidableEq E] in
private theorem radius_le (cost : E → ℚ) (es : List E) (a : E) (ha : a ∈ es) :
    |cost a| ≤ radius cost es := by
  induction es with
  | nil => simp at ha
  | cons b es ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact le_max_left _ _
    · exact (ih ha).trans (le_max_right _ _)

/-- Strictly favor the red color, even with negative input costs. -/
def initial (G : Network V E) (T : Finset V) (es : List E) (red : E → Bool)
    (cost : E → ℚ) : List E :=
  (Kruskal.scan G (T.card - 1) [] (Kruskal.order (price red cost (start es cost)) es)).dedup

private theorem raw_spec (G : Network V E) (es : List E) (s : ℕ) (w : E → ℚ) :
    let F := (Kruskal.scan G s [] (Kruskal.order w es)).toFinset
    F ⊆ es.toFinset ∧ Forest G F ∧ F.card ≤ s ∧ Local G es.toFinset w F := by
  let F := (Kruskal.scan G s [] (Kruskal.order w es)).toFinset
  have hnil : Forest G ([] : List E).toFinset := by simp [Forest]
  obtain ⟨hs,_,hf,hc,_⟩ := Kruskal.scan_spec G s [] (Kruskal.order w es) hnil (by simp)
  rw [Kruskal.order_set] at hs
  simp only [List.toFinset_nil, Finset.union_empty] at hf hc
  refine ⟨hs, hf, hc, ?_⟩
  intro a ha b hb _ hsep
  by_contra hnot
  have hsub : (F.filter (fun e => w e ≤ w b)) ⊆ F.erase a := by
    intro i hi
    obtain ⟨hmem,hw⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_erase.mpr ⟨fun he => hnot (he ▸ hw), hmem⟩
  have h := Kruskal.scan_threshold G s [] es w hnil (by simp)
    (fun e => w e ≤ w b) (fun _ _ h₁ h₂ => h₁.trans h₂)
  simp only [List.toFinset_nil, Finset.union_empty] at h
  rcases h with heq | hlift
  · have hle := Finset.card_le_card hsub
    have hpos := Finset.card_pos.mpr ⟨a,ha⟩
    rw [Finset.card_erase_of_mem ha] at hle
    change (F.filter (fun e => w e ≤ w b)).card = s at heq
    change (F.filter (fun e => w e ≤ w b)).card ≤ F.card - 1 at hle
    change F.card ≤ s at hc
    change 0 < F.card at hpos
    omega
  · exact hsep (reach_mono G hsub (hlift _ _
      (edge_reach G (Finset.mem_filter.mpr ⟨hb,le_rfl⟩))))

theorem initial_spec (G : Network V E) (T : Finset V) (es : List E)
    (red : E → Bool) (cost : E → ℚ) :
    let fs := initial G T es red cost
    fs.Nodup ∧ fs.toFinset ⊆ es.toFinset ∧ Forest G fs.toFinset ∧
    fs.toFinset.card ≤ T.card - 1 ∧
    Local G es.toFinset (price red cost (start es cost)) fs.toFinset := by
  simpa [initial] using And.intro
    (List.nodup_dedup (Kruskal.scan G (T.card - 1) []
      (Kruskal.order (price red cost (start es cost)) es)))
    (raw_spec G es (T.card - 1) (price red cost (start es cost)))

variable {G : Network V E} {T : Finset V} {es : List E} {red : E → Bool}
variable {cost : E → ℚ} {F H : Finset E}

theorem initial_full (ht : T.Nonempty) (hi : Inside G T es.toFinset)
    (hs : H ⊆ es.toFinset) (hh : Balanced.Tree G T H)
    (red : E → Bool) (cost : E → ℚ) :
    (initial G T es red cost).toFinset.card = T.card - 1 := by
  have h := Kruskal.exchange_saturates G (T.card - 1) es []
    (price red cost (start es cost)) T H (by simpa [Inside] using hi) (by simpa using hs)
    hh.1 (tree_card ht hh).symm.le
  simpa [initial, Kruskal.exchange, Kruskal.scan] using h

theorem maximal_red (hf : Balanced.Tree G T F) (hfu : F ⊆ es.toFinset)
    (hl : Local G es.toFinset (price red cost (start es cost)) F)
    (hh : Balanced.Tree G T H) (hhu : H ⊆ es.toFinset) : count red H ≤ count red F := by
  by_contra h
  obtain ⟨a,ha,b,hb,hna,hb',hn,hsep⟩ :=
    more_color hf hh (fun e => red e = true) (Nat.lt_of_not_ge h)
  have hle := hl a ha b (hhu hb) hn hsep
  simp [price, start, hna, hb'] at hle
  have hlower := (abs_le.mp (radius_le cost es a (List.mem_toFinset.mp (hfu ha)))).1
  have hupper := (abs_le.mp (radius_le cost es b (List.mem_toFinset.mp (hhu hb)))).2
  linarith only [hlower, hupper, hle]

end KSum.ExactMST

/-!
# One step of the parametric sweep

Test each red-out, blue-in exchange using explicit connectivity labels.
The least price difference is the next parameter where one such pair ties.
No ordering among multiple simultaneous ties is required.
-/
namespace KSum.ExactMST
open Physical

variable {V E : Type} [DecidableEq V] [DecidableEq E]

def remaining (fs : List E) (a : E) := fs.filter (fun e => decide (e ≠ a))

theorem remaining_set (fs : List E) (a : E) :
    (remaining fs a).toFinset = fs.toFinset.erase a := by
  simp only [remaining, List.toFinset_filter, decide_eq_true_eq, Finset.filter_ne']

def offers (G : Network V E) (es : List E) (red : E → Bool) (fs : List E) : List (E × E) :=
  (fs.flatMap fun a => es.map fun b => (a,b)).filter fun p =>
    let m := Kruskal.mergers G (remaining fs p.1)
    decide (red p.1 = true ∧ red p.2 = false ∧ p.2 ∉ fs ∧
      Kruskal.label m (G.ends p.2).1 ≠ Kruskal.label m (G.ends p.2).2)

def choose (G : Network V E) (es : List E) (red : E → Bool) (cost : E → ℚ) (fs : List E) :=
  List.argmin (fun p => cost p.2 - cost p.1) (offers G es red fs)

theorem offers_length (G : Network V E) (es : List E) (red : E → Bool) (fs : List E) :
    (offers G es red fs).length ≤ fs.length * es.length := by
  apply (List.length_filter_le ..).trans
  induction fs with
  | nil => simp
  | cons a fs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      Nat.succ_mul]
    omega

variable {G : Network V E} {T : Finset V} {fs es : List E} {red : E → Bool} {cost : E → ℚ}
variable {a b : E} {t : ℚ}

theorem mem_offers :
    (a,b) ∈ offers G es red fs ↔ a ∈ fs.toFinset ∧ b ∈ es.toFinset ∧
      red a = true ∧ red b = false ∧ b ∉ fs.toFinset ∧
      ¬ Reach G (fs.toFinset.erase a) (G.ends b).1 (G.ends b).2 := by
  simp [offers, and_assoc, Kruskal.label_eq, remaining_set]

theorem choose_exists {H : Finset E} (ht : T.Nonempty)
    (hf : Balanced.Tree G T fs.toFinset) (hh : Balanced.Tree G T H) (hs : H ⊆ es.toFinset)
    (hc : count red H < count red fs.toFinset) (cost : E → ℚ) :
    ∃ a b, choose G es red cost fs = some (a,b) := by
  have hblue :
      (fs.toFinset.filter (fun e => ¬ red e = true)).card <
      (H.filter (fun e => ¬ red e = true)).card := by
    have h₁ := Finset.card_filter_add_card_filter_not (s := fs.toFinset) (fun e => red e = true)
    have h₂ := Finset.card_filter_add_card_filter_not (s := H) (fun e => red e = true)
    have h₃ := tree_card ht hf
    have h₄ := tree_card ht hh
    unfold count at hc
    omega
  obtain ⟨a,ha,b,hb,hra,hrb,hbn,hsep⟩ :=
    more_color hf hh (fun e => ¬ red e = true) hblue
  have hm : (a,b) ∈ offers G es red fs :=
    mem_offers.mpr ⟨ha,hs hb,of_not_not hra,by simpa using hrb,hbn,hsep⟩
  cases h : choose G es red cost fs with
  | none =>
    unfold choose at h
    rw [List.argmin_eq_none.mp h] at hm
    simp at hm
  | some p => exact ⟨p.1,p.2,rfl⟩

/-- As the penalty increases, only a red-out, blue-in test can tighten.
The first tight pair keeps the old tree optimal at its new parameter. -/
private theorem next_local
    (hl : Local G es.toFinset (price red cost t) fs.toFinset)
    (hc : choose G es red cost fs = some (a,b)) :
    Local G es.toFinset (price red cost (cost b - cost a)) fs.toFinset := by
  unfold choose at hc
  obtain ⟨ha,hb,hra,hrb,hbn,hsep⟩ := mem_offers.mp (List.argmin_mem hc)
  have hle := hl a ha b hb hbn hsep
  simp [price,hra,hrb] at hle
  intro i hi j hj hn hsep'
  have h := hl i hi j hj hn hsep'
  cases ri : red i <;> cases rj : red j
  · simpa [price,ri,rj] using h
  · simp [price,ri,rj] at h ⊢
    linarith only [h, hle]
  · have hm : (i,j) ∈ offers G es red fs := mem_offers.mpr ⟨hi,hj,ri,rj,hn,hsep'⟩
    have hmin : cost b - cost a ≤ cost j - cost i := List.le_of_mem_argmin hm hc
    simp [price,ri,rj]
    linarith only [hmin]
  · simpa [price,ri,rj] using h

theorem choose_spec (ht : T.Nonempty) (hi : Inside G T es.toFinset)
    (hn : fs.Nodup) (hs : fs.toFinset ⊆ es.toFinset) (hf : Balanced.Tree G T fs.toFinset)
    (hl : Local G es.toFinset (price red cost t) fs.toFinset)
    (hc : choose G es red cost fs = some (a,b)) :
    let gs := b :: remaining fs a
    gs.Nodup ∧ gs.toFinset ⊆ es.toFinset ∧ Balanced.Tree G T gs.toFinset ∧
    count red gs.toFinset + 1 = count red fs.toFinset ∧
    Local G es.toFinset (price red cost (cost b - cost a)) gs.toFinset := by
  have hl' := next_local hl hc
  unfold choose at hc
  obtain ⟨ha,hb,hra,hrb,hbn,hsep⟩ := mem_offers.mp (List.argmin_mem hc)
  have hsub : insert b (fs.toFinset.erase a) ⊆ es.toFinset :=
    Finset.insert_subset_iff.mpr ⟨hb, (Finset.erase_subset ..).trans hs⟩
  have ht' := swap_tree ht hf ha hbn (hi b hb) hsep
  have hn' : b ∉ remaining fs a := fun h =>
    hbn (List.mem_toFinset.mpr (List.mem_filter.mp h).1)
  dsimp only
  rw [List.toFinset_cons, remaining_set]
  refine ⟨List.nodup_cons.mpr ⟨hn',hn.filter _⟩, hsub, ht', ?_, ?_⟩
  · have ha' : a ∈ fs.toFinset.filter (fun e => red e = true) :=
      Finset.mem_filter.mpr ⟨ha,hra⟩
    unfold count
    simp only [Finset.filter_insert, hrb, Bool.false_eq_true, ite_false, Finset.filter_erase,
      Finset.card_erase_of_mem ha']
    have := Finset.card_pos.mpr ⟨a,ha'⟩
    omega
  · apply Minimum.local_test ht hi ht' hsub
    intro H hhu hh
    rw [swap_sum _ ha hbn]
    have he : price red cost (cost b - cost a) a = price red cost (cost b - cost a) b := by
      simp [price, hra, hrb]
    rw [he, sub_add_cancel]
    exact hl'.minimum ht hf hs H hhu hh

end KSum.ExactMST

/-!
# Exact red count, minimum weight spanning tree

The procedure performs one Kruskal run with a negative red penalty.
It then increases the penalty to the next tight red-out, blue-in exchange,
stopping after the required number of exchanges. A tie changes the red count
by one, including when several exchanges become tight together.
Costs are arbitrary rationals and the input may repeat ID entries.
-/

namespace KSum.ExactMST

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- The penalty is needed only in the proof. The loop computes each next
breakpoint directly by minimizing a difference of two original costs. -/
def descend (G : Network V E) (es : List E) (red : E → Bool) (cost : E → ℚ) :
    ℕ → List E → Option (List E)
  | 0, fs => some fs
  | n + 1, fs =>
    match choose G es red cost fs with
    | none => none
    | some (a,b) => descend G es red cost n (b :: remaining fs a)

def solve (G : Network V E) (T : Finset V) (es : List E) (red : E → Bool)
    (cost : E → ℚ) (q : ℕ) : Option (List E) :=
  let fs := initial G T es red cost
  let r := count red fs.toFinset
  if fs.toFinset.card = T.card - 1 ∧ q ≤ r then
    descend G es red cost (r - q) fs
  else none

def Feasible (G : Network V E) (T : Finset V) (es : List E)
    (red : E → Bool) (q : ℕ) (F : Finset E) :=
  F ⊆ es.toFinset ∧ Balanced.Tree G T F ∧ count red F = q

def Outcome (G : Network V E) (T : Finset V) (es : List E) (red : E → Bool)
    (cost : E → ℚ) (q : ℕ) : Option (List E) → Prop
  | none => ¬ ∃ F, Feasible G T es red q F
  | some fs => fs.Nodup ∧ Feasible G T es red q fs.toFinset ∧
    ∀ F, Feasible G T es red q F → (∑ e ∈ fs.toFinset, cost e) ≤ ∑ e ∈ F, cost e

variable {G : Network V E} {T : Finset V} {fs es : List E} {red : E → Bool}
variable {cost : E → ℚ} {t : ℚ} {q : ℕ}

private theorem descend_spec (ht : T.Nonempty) (hi : Inside G T es.toFinset)
    (hn : fs.Nodup) (hs : fs.toFinset ⊆ es.toFinset) (hf : Balanced.Tree G T fs.toFinset)
    (hl : Local G es.toFinset (price red cost t) fs.toFinset)
    (n : ℕ) (hc : count red fs.toFinset = q + n) :
    Outcome G T es red cost q (descend G es red cost n fs) := by
  induction n generalizing fs t with
  | zero =>
    have hr : count red fs.toFinset = q := by omega
    refine ⟨hn, ⟨hs,hf,hr⟩, ?_⟩
    rintro H ⟨hhu,hh,hhq⟩
    have hle := hl.minimum ht hf hs H hhu hh
    rw [price_sum, price_sum, hr, hhq] at hle
    exact le_of_add_le_add_right hle
  | succ n ih =>
    rw [descend]
    cases h : choose G es red cost fs with
    | none =>
      rintro ⟨H,hhu,hh,hhq⟩
      obtain ⟨a,b,he⟩ := choose_exists ht hf hh hhu (red := red) (by omega) cost
      rw [h] at he
      contradiction
    | some p =>
      obtain ⟨a,b⟩ := p
      obtain ⟨hn',hs',hf',hc',hl'⟩ := choose_spec ht hi hn hs hf hl h
      exact ih hn' hs' hf' hl' (by omega)

theorem solve_spec (ht : T.Nonempty) (hi : Inside G T es.toFinset)
    (red : E → Bool) (cost : E → ℚ) (q : ℕ) :
    Outcome G T es red cost q (solve G T es red cost q) := by
  obtain ⟨hn,hs,hf,_,hl⟩ := initial_spec G T es red cost
  unfold solve
  dsimp only
  split
  · rename_i h
    have htree := tree_of_card ht hf (hi.subset hs) h.1
    exact descend_spec ht hi hn hs htree hl _ (by omega)
  · rename_i h
    rintro ⟨H,hhu,hh,hhq⟩
    have he := initial_full ht hi hhu hh red cost
    have htree := tree_of_card ht hf (hi.subset hs) he
    have hle := maximal_red htree hs hl hh hhu
    exact h ⟨he,hhq ▸ hle⟩

theorem solve_none_iff (ht : T.Nonempty) (hi : Inside G T es.toFinset)
    (red : E → Bool) (cost : E → ℚ) (q : ℕ) :
    solve G T es red cost q = none ↔
      ¬ ∃ F ⊆ es.toFinset, Balanced.Tree G T F ∧ (F.filter fun e => red e).card = q := by
  have h := solve_spec ht hi red cost q
  cases he : solve G T es red cost q with
  | none =>
    rw [he] at h
    exact ⟨fun _ => h, fun _ => rfl⟩
  | some fs =>
    rw [he] at h
    exact ⟨fun h => by contradiction, fun hn => (hn ⟨fs.toFinset,h.2.1⟩).elim⟩

theorem solve_some (ht : T.Nonempty) (hi : Inside G T es.toFinset)
    (h : solve G T es red cost q = some fs) :
    fs.Nodup ∧ fs.toFinset ⊆ es.toFinset ∧ Balanced.Tree G T fs.toFinset ∧
      (fs.toFinset.filter fun e => red e).card = q ∧
      ∀ F ⊆ es.toFinset, Balanced.Tree G T F → (F.filter fun e => red e).card = q →
        (∑ e ∈ fs.toFinset, cost e) ≤ ∑ e ∈ F, cost e := by
  have hs := solve_spec ht hi red cost q
  rw [h] at hs
  obtain ⟨hn,⟨hsub,htree,hcount⟩,hle⟩ := hs
  exact ⟨hn,hsub,htree,hcount,fun F hF hT hr => hle F ⟨hF,hT,hr⟩⟩

theorem solve_length (ht : T.Nonempty) (hi : Inside G T es.toFinset)
    (h : solve G T es red cost q = some fs) : fs.length = T.card - 1 := by
  obtain ⟨hn,_,hf,_⟩ := solve_some ht hi h
  exact (List.toFinset_card_of_nodup hn).symm.trans (tree_card ht hf)

private theorem sum_ids (c : E → ℚ) (hn : fs.Nodup) :
    (fs.map c).sum = ∑ e ∈ fs.toFinset, c e := by
  induction fs with
  | nil => simp
  | cons a fs ih =>
    obtain ⟨ha,hfs⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.sum_cons, ih hfs, List.toFinset_cons,
      Finset.sum_insert (by simpa using ha)]

theorem solve_list_min (ht : T.Nonempty) (hi : Inside G T es.toFinset)
    (h : solve G T es red cost q = some fs) {F : Finset E}
    (hs : F ⊆ es.toFinset) (hf : Balanced.Tree G T F) (hc : (F.filter fun e => red e).card = q) :
    (fs.map cost).sum ≤ ∑ e ∈ F, cost e := by
  obtain ⟨hn,_,_,_,hle⟩ := solve_some ht hi h
  rw [sum_ids cost hn]
  exact hle F hs hf hc

/-- Upper bound on the actual recursion argument of the sweep. -/
theorem sweep_length (G : Network V E) (T : Finset V) (es : List E)
    (red : E → Bool) (cost : E → ℚ) (q : ℕ) :
    count red (initial G T es red cost).toFinset - q ≤ min (T.card - 1) es.length := by
  obtain ⟨_,hs,_,hc,_⟩ := initial_spec G T es red cost
  apply (Nat.sub_le ..).trans
  exact (Finset.card_filter_le _ _).trans
    (le_min hc ((Finset.card_le_card hs).trans (List.toFinset_card_le es)))

end KSum.ExactMST
