import Steiner.ClientTrees
import Steiner.RedMST

/-!
# Physical offers for an exact-red initialization

An ordinary source contributes its own client label. A site source
contributes the virtual root, even if the same physical point is a client.
The distinct labels test therefore never drops a site-client attachment.
-/
namespace KSum.Facility
open KSum.Balanced Physical

variable {V E : Type} [DecidableEq V] [DecidableEq E]

private def origins (js ws : List V) : List (Option V × V) :=
  (js.map fun j => (some j,j)) ++ (ws.map fun f => (none,f))

private def connect (G : Network V E) (es : List E) (c : E → ℚ)
    (u : Option V × V) (y : V) : Option (Atom V E) :=
  if u.1 = some y then none else
    (Distance.shortest G es c u.2 y).map (fun p => ⟨(u.1,some y),u.2,p.2⟩)

def seedPool (G : Network V E) (es : List E) (c : E → ℚ) (js ws : List V) :
    List (Atom V E) :=
  (origins js ws).flatMap fun u => js.filterMap (connect G es c u)

def seed (G : Network V E) (es : List E) (c : E → ℚ) (φ : V → ℚ)
    (js ws : List V) (q : ℕ) : Option (List (Atom V E)) :=
  ExactMST.solve (graph V E) (ground js.toFinset) (seedPool G es c js ws)
    color (charge c φ) q

variable {G : Network V E} {es : List E} {c : E → ℚ} {φ : V → ℚ} {js ws : List V}
    {i : Atom V E} {A : Finset (Atom V E)} {q : ℕ} {fs : List (Atom V E)}

omit [DecidableEq E] in
theorem seedPool_length (G : Network V E) (es : List E) (c : E → ℚ) (js ws : List V) :
    (seedPool G es c js ws).length ≤ (js.length + ws.length) * js.length := by
  have h (l : List (Option V × V)) :
      (l.flatMap fun u => js.filterMap (connect G es c u)).length ≤ l.length * js.length := by
    induction l with
    | nil => simp
    | cons u l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have ht := List.length_filterMap_le (connect G es c u) js
      omega
  simpa [seedPool, origins] using h (origins js ws)

theorem seedPool_good (h : i ∈ seedPool G es c js ws) : Good G js.toFinset ws.toFinset i := by
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,he⟩ := List.mem_filterMap.mp hm
  unfold connect at he
  split at he
  · contradiction
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp he
  have hr := (Distance.shortest_walk hp).1.reach
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    refine ⟨?_,?_,?_,hr⟩
    · simp [ground,clients,hx]
    · simp [ground,clients,hy]
    · simp [color]
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hu
    refine ⟨Finset.mem_insert_self ..,?_,fun _ => List.mem_toFinset.mpr hf,hr⟩
    simp [ground,clients,hy]

theorem seedPool_inside (G : Network V E) (es : List E) (c : E → ℚ) (js ws : List V) :
    ExactMST.Inside (graph V E) (ground js.toFinset) (seedPool G es c js ws).toFinset := by
  intro a ha
  have h := seedPool_good (List.mem_toFinset.mp ha)
  exact ⟨h.1,h.2.1⟩

private theorem get_link (hc : ∀ e, 0 ≤ c e) (all : ∀ e, e ∈ es)
    {u : Option V} {x y : V} {d : ℝ}
    (hu : (u,x) ∈ origins js ws) (hy : y ∈ js.toFinset) (hne : u ≠ some y)
    (hr : Normalize.Route G (fun e => (c e : ℝ)) x y d) :
    ∃ a ∈ (seedPool G es c js ws).toFinset,
      a.ends = (u,some y) ∧ a.site = x ∧
      (∑ e ∈ support a, (c e : ℝ)) ≤ d := by
  obtain ⟨F,hpath,hprice⟩ := hr
  obtain ⟨p,hp,hcost⟩ := Distance.shortest_complete hc all hpath
  refine ⟨⟨(u,some y),x,p.2⟩, ?_,rfl,rfl,?_⟩
  · apply List.mem_toFinset.mpr
    apply List.mem_flatMap.mpr
    refine ⟨(u,x),hu,List.mem_filterMap.mpr ⟨y,List.mem_toFinset.mp hy,?_⟩⟩
    simp [connect,hne,hp]
  · exact (Distance.shortest_exact hc all hp).2.1.le.trans (hcost.trans hprice)

theorem seedPool_blue (hc : ∀ e, 0 ≤ c e) (all : ∀ e, e ∈ es)
    {x y : V} {d : ℝ} (hx : x ∈ js.toFinset) (hy : y ∈ js.toFinset)
    (hne : x ≠ y) (hr : Normalize.Route G (fun e => (c e : ℝ)) x y d)
    (ws : List V) (φ : V → ℚ) :
    ∃ a ∈ (seedPool G es c js ws).toFinset, a.ends = (some x,some y) ∧
      color a = false ∧ (charge c φ a : ℝ) ≤ d := by
  have hu : (some x,x) ∈ origins js ws :=
    List.mem_append_left _ (List.mem_map.mpr ⟨x,List.mem_toFinset.mp hx,rfl⟩)
  obtain ⟨a,ha,he,_,hprice⟩ := get_link hc all hu hy (by simpa using hne) hr
  have hblue : color a = false := by simp [color,he]
  exact ⟨a,ha,he,hblue,by simpa [charge,opening,hblue] using hprice⟩

theorem seedPool_red (hc : ∀ e, 0 ≤ c e) (all : ∀ e, e ∈ es)
    {f x : V} {d : ℝ} (hf : f ∈ ws.toFinset) (hx : x ∈ js.toFinset)
    (hr : Normalize.Route G (fun e => (c e : ℝ)) f x d) (φ : V → ℚ) :
    ∃ a ∈ (seedPool G es c js ws).toFinset, a.ends = (none,some x) ∧
      color a = true ∧ (charge c φ a : ℝ) ≤ d + φ f := by
  have hu : (none,f) ∈ origins js ws :=
    List.mem_append_right _ (List.mem_map.mpr ⟨f,List.mem_toFinset.mp hf,rfl⟩)
  obtain ⟨a,ha,he,hf',hprice⟩ := get_link hc all hu hx (by simp) hr
  have hred : color a = true := by simp [color,he]
  exact ⟨a,ha,he,hred,by simpa [charge,opening,hred,hf'] using hprice⟩

end KSum.Facility

/-! The initial tree pays a separate charge for each atom. Sharing
a physical edge in the harmonic ledger can only reduce this total. -/
namespace KSum.Facility
open KSum.Balanced Physical

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {G : Network V E} {es : List E} {c : E → ℚ} {φ : V → ℚ} {js ws : List V}
    {A : Finset (Atom V E)} {q : ℕ} {fs : List (Atom V E)}

omit [DecidableEq V] in
private theorem single_energy (c : E → ℚ) (φ : V → ℚ) (i : Atom V E) :
    energy c φ {i} = (charge c φ i : ℝ) := by
  have h (e : E) :
      H ((Ledger.users support {i} e).card) = if e ∈ support i then 1 else 0 := by
    by_cases he : e ∈ support i
    · simp [Ledger.users,Finset.filter_singleton,he]
    · simp [Ledger.users,Finset.filter_singleton,he]
  have hf : (Finset.univ.filter (fun e => e ∈ support i)) = support i := by ext; simp
  simp only [energy, Ledger.energy, potential, h, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, hf, Finset.sum_singleton, charge, Rat.cast_add, Rat.cast_sum]

theorem energy_le_charge (hc : ∀ e, 0 ≤ c e) (φ : V → ℚ) (A : Finset (Atom V E)) :
    energy c φ A ≤ ∑ i ∈ A, (charge c φ i : ℝ) := by
  induction A using Finset.induction_on with
  | empty => simp [energy, Ledger.energy, potential, Ledger.users]
  | @insert i A hi ih =>
    have hdis : Disjoint ({i} : Finset (Atom V E)) A := Finset.disjoint_singleton_left.mpr hi
    have hle := Ledger.union_le Finset.univ (fun e => (c e : ℝ)) support
      (fun a => (opening φ a : ℝ)) (fun e _ => Rat.cast_nonneg.mpr (hc e)) hdis
    rw [Finset.sum_insert hi, ← single_energy]
    rw [Finset.singleton_union] at hle
    exact hle.trans (add_le_add le_rfl ih)

theorem seed_spec (hc : ∀ e, 0 ≤ c e) (h : seed G es c φ js ws q = some fs) :
    fs.Nodup ∧ fs.toFinset ⊆ (seedPool G es c js ws).toFinset ∧
      (∀ i ∈ fs.toFinset, Good G js.toFinset ws.toFinset i) ∧
      Balanced.Tree (graph V E) (ground js.toFinset) fs.toFinset ∧
      (reds fs.toFinset).card = q ∧
      energy c φ fs.toFinset ≤ ∑ i ∈ fs.toFinset, (charge c φ i : ℝ) := by
  obtain ⟨hn,hs,ht,hr,_⟩ := ExactMST.solve_some
    (Finset.insert_nonempty _ _) (seedPool_inside G es c js ws) h
  exact ⟨hn,hs,fun _ hi => seedPool_good (List.mem_toFinset.mp (hs hi)),ht,hr,
    energy_le_charge hc φ fs.toFinset⟩

omit [Fintype E] in
theorem seed_none_iff (G : Network V E) (es : List E) (c : E → ℚ) (φ : V → ℚ)
    (js ws : List V) (q : ℕ) :
    seed G es c φ js ws q = none ↔ ¬ ∃ A ⊆ (seedPool G es c js ws).toFinset,
      Balanced.Tree (graph V E) (ground js.toFinset) A ∧ (reds A).card = q :=
  ExactMST.solve_none_iff (Finset.insert_nonempty _ _) (seedPool_inside G es c js ws)
    color (charge c φ) q

theorem seed_from_tree (hc : ∀ e, 0 ≤ c e) (φ : V → ℚ)
    (hs : A ⊆ (seedPool G es c js ws).toFinset)
    (ht : Balanced.Tree (graph V E) (ground js.toFinset) A) (hr : (reds A).card = q) :
    ∃ fs, seed G es c φ js ws q = some fs ∧
      energy c φ fs.toFinset ≤ ∑ i ∈ A, (charge c φ i : ℝ) := by
  cases h : seed G es c φ js ws q with
  | none => exact ((seed_none_iff G es c φ js ws q).mp h ⟨A,hs,ht,hr⟩).elim
  | some fs =>
    obtain ⟨_,_,_,_,hle⟩ := ExactMST.solve_some
      (Finset.insert_nonempty _ _) (seedPool_inside G es c js ws) h
    refine ⟨fs,rfl,(energy_le_charge hc φ fs.toFinset).trans ?_⟩
    exact_mod_cast hle A hs ht hr

end KSum.Facility

/-! The initial decomposition supplies one red and at most |K|-1
blue offers for each nonempty customer part K. -/
namespace KSum.Facility
open Physical Normalize BTree FacilityDecomp

variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {es : List E} {c : E → ℚ} {φ : V → ℚ} {js ws : List V}
    {K : Finset V} {f : V} {A : Finset (Atom V E)} {s : Segment V}

structure SeedBlock (pool : Finset (Atom V E)) (K : Finset V)
    (c : E → ℚ) (φ : V → ℚ) (r : ℝ) (A : Finset (Atom V E)) : Prop where
  subset : A ⊆ pool
  target : ∀ i ∈ A, ∃ y ∈ K, i.ends.2 = some y
  linked : ∀ x ∈ K, Reach (graph V E) A (some x) none
  size : A.card ≤ K.card
  one : (reds A).card = 1
  price : (∑ i ∈ A, (charge c φ i : ℝ)) ≤ r

private theorem backwards {x y : Option V} (h : Reach (graph V E) A x y) :
    Reach (graph V E) A y x := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    exact Network.compose (graph V E) (.tail .refl ((graph V E).adj_symm hs)) ih

private theorem link_labels {p : BTree V} {x y : V} {a : Atom V E}
    (ha : a ∈ A) (he : a.ends = (some x,some y)) (hl : p.labels = [x,y]) :
    ∀ u ∈ p.labels, ∀ v ∈ p.labels, Reach (graph V E) A (some u) (some v) := by
  have hstep : Reach (graph V E) A a.ends.1 a.ends.2 := ExactMST.edge_reach (graph V E) ha
  rw [he] at hstep
  intro u hu v hv
  simp only [hl,List.mem_cons,List.not_mem_nil,or_false] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact .refl
  · exact hstep
  · exact backwards hstep
  · exact .refl

private theorem blues (hc : ∀ e, 0 ≤ c e) (all : ∀ e, e ∈ es)
    (ws : List V) (φ : V → ℚ) (hk : K ⊆ js.toFinset)
    (ps : List (BTree V))
    (hp : ∀ p ∈ ps, ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ p.labels = [x,y] ∧
      Route G (fun e => (c e : ℝ)) x y p.cost) :
    ∃ A ⊆ (seedPool G es c js ws).toFinset,
      (∀ i ∈ A, ∃ y ∈ K, i.ends.2 = some y) ∧
      (∀ i ∈ A, color i = false) ∧
      (∀ p ∈ ps, ∀ u ∈ p.labels, ∀ v ∈ p.labels,
        Reach (graph V E) A (some u) (some v)) ∧
      A.card ≤ (ps.map blue).sum ∧
      (∑ i ∈ A, (charge c φ i : ℝ)) ≤ (ps.map cost).sum := by
  induction ps with
  | nil => exact ⟨∅, by simp⟩
  | cons p ps ih =>
    obtain ⟨x,hx,y,hy,hne,hl,hr⟩ := hp p List.mem_cons_self
    obtain ⟨a,ha,he,hcol,hprice⟩ := seedPool_blue hc all (hk hx) (hk hy) hne hr ws φ
    obtain ⟨A,hsub,ht,hb,hlink,hsize,hcost⟩ := ih
      (fun t hm => hp t (List.mem_cons_of_mem _ hm))
    refine ⟨insert a A, Finset.insert_subset_iff.mpr ⟨ha,hsub⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨y,hy,by rw [he]⟩
      · exact ht _ hi
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hcol
      · exact hb _ hi
    · intro t hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact link_labels (Finset.mem_insert_self ..) he hl
      · exact fun u hu v hv => reach_mono (graph V E) (Finset.subset_insert ..)
          (hlink t hm u hu v hv)
    · have hp1 : blue p = 1 := by simp [blue,hl]
      rw [List.map_cons,List.sum_cons,hp1]
      have := Finset.card_insert_le a A
      omega
    · rw [List.map_cons,List.sum_cons]
      by_cases hin : a ∈ A
      · rw [Finset.insert_eq_of_mem hin]
        have nonneg := route_nonneg (fun e => Rat.cast_nonneg.mpr (hc e)) hr
        exact hcost.trans (le_add_of_nonneg_left nonneg)
      · rw [Finset.sum_insert hin]
        exact add_le_add hprice hcost

private theorem lift_links {ps : List (BTree V)} {x y : V}
    (h : ∀ p ∈ ps, ∀ u ∈ p.labels, ∀ v ∈ p.labels,
      Reach (graph V E) A (some u) (some v)) (hl : Linked ps x y) :
    Reach (graph V E) A (some x) (some y) := by
  induction hl with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨p,hp,hu,hv⟩ := step
    exact Network.compose (graph V E) ih (h p hp _ hu _ hv)

theorem seedBlock_of_segment (hc : ∀ e, 0 ≤ c e) (all : ∀ e, e ∈ es)
    (φ : V → ℚ) (hk : K ⊆ js.toFinset) (hf : f ∈ ws.toFinset)
    (v : s.Valid G (fun e => (c e : ℝ)) 1 f K)
    (p : s.Pairs G (fun e => (c e : ℝ)) f K) :
    ∃ A, SeedBlock (seedPool G es c js ws).toFinset K c φ (s.price + φ f) A := by
  obtain ⟨⟨x,hx,hh,hr⟩,hp⟩ := p
  obtain ⟨a,ha,he,hred,hprice⟩ := seedPool_red hc all hf (hk hx) hr φ
  obtain ⟨A,hsub,ht,hb,hlink,hsize,hcost⟩ := blues hc all ws φ hk s.tail hp
  have hn : a ∉ A := fun h => Bool.noConfusion ((hb _ h).symm.trans hred)
  refine ⟨insert a A,Finset.insert_subset_iff.mpr ⟨ha,hsub⟩,?_,?_,?_,?_,?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨x,hx,by rw [he]⟩
    · exact ht _ hi
  · intro y hy
    have hpath : Reach (graph V E) A (some y) (some s.head.rep) := by
      refine lift_links ?_ (v.linked y hy)
      intro t hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · rw [hh]
        intro u hu w hw
        rw [List.mem_singleton.mp hu,List.mem_singleton.mp hw]
      · exact hlink _ hmem
    rw [hh] at hpath
    have hsite : Reach (graph V E) (insert a A) a.ends.1 a.ends.2 :=
      ExactMST.edge_reach _ (Finset.mem_insert_self ..)
    rw [he] at hsite
    exact Network.compose (graph V E)
      (reach_mono (graph V E) (Finset.subset_insert ..) hpath) (backwards hsite)
  · have hc' := v.count
    simp only [Segment.count,Segment.trees,hh,List.map_cons,List.sum_cons,
      show blue (.tip x) = 0 from rfl, zero_add] at hc'
    rw [Finset.card_insert_of_notMem hn]
    omega
  · have hnone : A.filter (fun i => color i = true) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi
      simp [hb i hi]
    simp [reds,Finset.filter_insert,hred,hnone]
  · rw [Finset.sum_insert hn]
    simp only [Segment.price,Segment.trees,hh,List.map_cons,List.sum_cons,
      show cost (.tip x) = 0 from rfl, zero_add]
    linarith only [hcost,hprice]

end KSum.Facility

/-! Assemble disjoint customer parts into a single comparison tree. -/
namespace KSum.Facility
open Physical FacilityDecomp
variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {es : List E} {c : E → ℚ} {φ : V → ℚ} {js ws : List V}
    {F : Finset E} {A : Finset (Atom V E)} {J R O : Finset V}
    {K : V → Finset V} {I : V → Segment V}

private theorem seed_tree (hi : ExactMST.Inside (graph V E) (ground J) A)
    (hr : ∀ j ∈ J, Reach (graph V E) A (some j) none)
    (hc : A.card ≤ J.card) : Balanced.Tree (graph V E) (ground J) A := by
  have hg : (ground J).card = J.card + 1 := by
    have hinj : Function.Injective (some : V → Option V) := fun _ _ h => Option.some.inj h
    unfold ground clients
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective J hinj]
  have hnil : (none : Option V) ∈ ground J := Finset.mem_insert_self ..
  have hq : Quota (graph V E) A (ground J) 1 := by
    refine ⟨{none},⟨Finset.singleton_subset_iff.mpr hnil,?_,?_⟩,Finset.card_singleton _⟩
    · intro u hu
      refine ⟨none,Finset.mem_singleton_self _,?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact .refl
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
        exact hr j hj
    · intro u hu v hv _
      exact (Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm
  obtain ⟨B,hs,hf,hsize⟩ := forest_trim_rank (graph V E) hi (le_refl 1) (by omega) hq
  have heq := Finset.eq_of_subset_of_card_le hs (by omega)
  subst B
  exact ExactMST.tree_of_card ⟨none,hnil⟩ hf hi hsize

private theorem site_disjoint (u : Assignment G F J O R K)
    {U : Finset (Atom V E)} {B : V → Finset (Atom V E)} {r : V → ℝ}
    (h : ∀ f ∈ R, SeedBlock U (K f) c φ (r f) (B f)) :
    (R : Set V).PairwiseDisjoint B := by
  intro f hf g hg hne
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨x,hx,ex⟩ := (h f hf).target i hi
  obtain ⟨y,hy,ey⟩ := (h g hg).target i hj
  have he := Option.some.inj (ex.symm.trans ey)
  exact Finset.disjoint_left.mp (u.disjoint hf hg hne) hx (he.symm ▸ hy)

private theorem site_reds {B : V → Finset (Atom V E)}
    (hd : (R : Set V).PairwiseDisjoint B) (hr : ∀ f ∈ R, (reds (B f)).card = 1) :
    (reds (R.biUnion B)).card = R.card := by
  have he : reds (R.biUnion B) = R.biUnion (fun f => reds (B f)) := by
    ext i
    simp only [reds, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨f,hf,hi⟩,hc⟩
      exact ⟨f,hf,hi,hc⟩
    · rintro ⟨f,hf,hi,hc⟩
      exact ⟨⟨f,hf,hi⟩,hc⟩
  have hd' : (R : Set V).PairwiseDisjoint (fun f => reds (B f)) := by
    intro f hf g hg hne
    exact (hd hf hg hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [he, Finset.card_biUnion hd']
  exact (Finset.sum_congr rfl hr).trans (by simp)

/-- The client target of an atom determines its part. Thus no ID is
lost between parts, irrespective of repeated or overlapping routes. -/
theorem seed_tree_of_assignment (hc : ∀ e, 0 ≤ c e) (all : ∀ e, e ∈ es)
    (φ : V → ℚ) (ho : O ⊆ ws.toFinset) (u : Assignment G F js.toFinset O R K)
    (vi : ∀ f ∈ R, (I f).Valid G (fun e => (c e : ℝ)) 1 f (K f))
    (pi : ∀ f ∈ R, (I f).Pairs G (fun e => (c e : ℝ)) f (K f)) :
    ∃ A ⊆ (seedPool G es c js ws).toFinset,
      Balanced.Tree (graph V E) (ground js.toFinset) A ∧ (reds A).card = R.card ∧
      (∑ i ∈ A, (charge c φ i : ℝ)) ≤
        (∑ f ∈ R, (I f).price) + ∑ f ∈ R, (φ f : ℝ) := by
  classical
  let pool := (seedPool G es c js ws).toFinset
  have one (f : V) (hf : f ∈ R) :
      ∃ A, SeedBlock pool (K f) c φ ((I f).price + φ f) A := by
    have hk : K f ⊆ js.toFinset := fun _ hj => ((u.clients f hf _).mp hj).1
    exact seedBlock_of_segment hc all φ hk (ho (u.subset hf)) (vi f hf) (pi f hf)
  let B (f : V) := if hf : f ∈ R then Classical.choose (one f hf) else ∅
  have hb (f : V) (hf : f ∈ R) : SeedBlock pool (K f) c φ ((I f).price + φ f) (B f) := by
    simpa only [B, dite_eq_left hf] using Classical.choose_spec (one f hf)
  have hd := site_disjoint u hb
  have hs : R.biUnion B ⊆ pool := Finset.biUnion_subset.mpr fun f hf => (hb f hf).subset
  refine ⟨R.biUnion B,hs,?_,site_reds hd (fun f hf => (hb f hf).one),?_⟩
  · apply seed_tree ((seedPool_inside G es c js ws).subset hs)
    · intro j hj
      rw [← u.cover] at hj
      obtain ⟨f,hf,hjf⟩ := Finset.mem_biUnion.mp hj
      exact reach_mono (graph V E) (Finset.subset_biUnion_of_mem B hf) ((hb f hf).linked j hjf)
    · rw [Finset.card_biUnion hd, ← u.total]
      exact Finset.sum_le_sum fun f hf => (hb f hf).size
  · rw [Finset.sum_biUnion hd, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun f hf => (hb f hf).price

end KSum.Facility

/-!
# Initialization from a physical service solution

Both the initialized tree and the subsequent higher-arity comparison use
the same retained sites and customer partition. The algorithm evaluates
the exact red count without receiving either of these comparison objects.
-/

namespace KSum.Facility
open Physical FacilityDecomp

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {G : Network V E} {es : List E} {c : E → ℚ} {φ : V → ℚ} {js ws : List V}
    {k : ℕ} {F : Finset E} {O R : Finset V} {K : V → Finset V} {I : V → Segment V}

/-- The opening term is charged only once for each retained site.
It is compared to the opening sum of the original service solution. -/
theorem seed_for_assignment (hc : ∀ e, 0 ≤ c e) (hφ : ∀ f, 0 ≤ φ f)
    (all : ∀ e, e ∈ es) (hs : Served G js.toFinset ws.toFinset k F O)
    (u : Assignment G F js.toFinset O R K)
    (vi : ∀ f ∈ R, (I f).Valid G (fun e => (c e : ℝ)) 1 f (K f))
    (pi : ∀ f ∈ R, (I f).Pairs G (fun e => (c e : ℝ)) f (K f))
    (bi : (∑ f ∈ R, (I f).price) ≤ 2 * bill (fun e => (c e : ℝ)) F) :
    ∃ fs, seed G es c φ js ws R.card = some fs ∧
      energy c φ fs.toFinset ≤ 2 * bill (fun e => (c e : ℝ)) F + ∑ f ∈ O, (φ f : ℝ) := by
  obtain ⟨A,hsub,ht,hr,hprice⟩ := seed_tree_of_assignment hc all φ hs.1 u vi pi
  obtain ⟨fs,hseed,hcost⟩ := seed_from_tree hc φ hsub ht hr
  have hf := u.fees (fun f => (φ f : ℝ)) (fun f _ => Rat.cast_nonneg.mpr (hφ f))
  exact ⟨fs,hseed,hcost.trans (hprice.trans (add_le_add bi hf))⟩

/-- Joint output of the two comparison constructions. -/
theorem seed_comparison (hc : ∀ e, 0 ≤ c e) (hφ : ∀ f, 0 ≤ φ f)
    (all : ∀ e, e ∈ es) (hs : Served G js.toFinset ws.toFinset k F O) :
    ∃ (R : Finset V) (K : V → Finset V), Assignment G F js.toFinset O R K ∧
      (∃ fs, seed G es c φ js ws R.card = some fs ∧
        energy c φ fs.toFinset ≤ 2 * bill (fun e => (c e : ℝ)) F + ∑ f ∈ O, (φ f : ℝ)) ∧
      (∀ h : ℕ, 0 < h → ∃ S : V → Segment V,
        (∀ f ∈ R, (S f).Valid G (fun e => (c e : ℝ)) h f (K f)) ∧
        (∑ f ∈ R, (S f).price) ≤ (1 + 1 / (h : ℝ)) * bill (fun e => (c e : ℝ)) F) := by
  obtain ⟨R,K,u,⟨I,vi,pi,bi⟩,higher⟩ :=
    FacilityDecomp.comparison (fun e => Rat.cast_nonneg.mpr (hc e)) hs.2.2
  exact ⟨R,K,u,seed_for_assignment hc hφ all hs u vi pi bi,higher⟩

/-- The successful red count is in the enumerated range. This includes
the empty client set, in which case the count and initial tree are empty. -/
theorem seed_of_served (hc : ∀ e, 0 ≤ c e) (hφ : ∀ f, 0 ≤ φ f)
    (all : ∀ e, e ∈ es) (hs : Served G js.toFinset ws.toFinset k F O) :
    ∃ q ≤ min k (min js.toFinset.card ws.toFinset.card),
      (js.toFinset.Nonempty → 0 < q) ∧
      ∃ fs, seed G es c φ js ws q = some fs ∧
        energy c φ fs.toFinset ≤ 2 * bill (fun e => (c e : ℝ)) F + ∑ f ∈ O, (φ f : ℝ) := by
  obtain ⟨R,K,u,hseed,_⟩ := seed_comparison hc hφ all hs
  obtain ⟨hj,ho,hpos⟩ := u.sites
  exact ⟨R.card,le_min (ho.trans hs.2.1) (le_min hj (ho.trans (Finset.card_le_card hs.1))),
    hpos,hseed⟩

end KSum.Facility

/-!
# Recovering an actual facility solution

The virtual root is not a vertex of the input graph. Reaching it resets
the choice of attachment. Every subsequent nonroot vertex is served by
the site of the last root edge, even if the walk revisits the root.
-/

namespace KSum.Facility

open KSum.Balanced Physical

variable {V E : Type} [DecidableEq V] [DecidableEq E]

def searchData (es : List E) (js : List V) (c : E → ℚ) (φ : V → ℚ) (p : ℕ)
    (seed : List (Atom V E)) (menu : List (List (Atom V E))) :
    Search.Data (Option V) (Atom V E) E where
  G := graph V E
  T := ground js.toFinset
  R := reds (seed ++ menu.flatten).toFinset
  p := p
  menu := menu
  pool := es.toFinset
  price := c
  paths := support
  fee := opening φ

/-- Edge IDs and site IDs are each deduplicated, independently. -/
def decode (l : List (Atom V E)) : List E × List V :=
  ((l.flatMap Atom.route).dedup, ((l.filter color).map Atom.site).dedup)

def bought (U : Finset (Atom V E)) := U.biUnion support

def opened (U : Finset (Atom V E)) := (reds U).image Atom.site

theorem decode_nodup (l : List (Atom V E)) :
    (decode l).1.Nodup ∧ (decode l).2.Nodup :=
  ⟨List.nodup_dedup _, List.nodup_dedup _⟩

theorem decode_edges (l : List (Atom V E)) : (decode l).1.toFinset = bought l.toFinset := by
  ext e
  simp only [decode, List.toFinset_dedup, List.mem_toFinset, List.mem_flatMap, bought,
    Finset.mem_biUnion, support]

theorem decode_sites (l : List (Atom V E)) : (decode l).2.toFinset = opened l.toFinset := by
  ext f
  simp only [decode, List.toFinset_dedup, List.mem_toFinset, List.mem_map, List.mem_filter,
    opened, reds, Finset.mem_image, Finset.mem_filter]

variable {G : Network V E} {J W : Finset V} {U : Finset (Atom V E)}

omit [DecidableEq V] in
private theorem reverse_reach {F : Finset E} {x y : V} (h : Reach G F x y) :
    Reach G F y x := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact Network.compose G (.tail .refl (G.adj_symm step)) ih

private def attached (G : Network V E) (U : Finset (Atom V E)) : Option V → Prop
  | none => True
  | some v => ∃ f ∈ opened U, Reach G (bought U) f v

private theorem attached_step {x y : Option V}
    (good : ∀ i ∈ U, Good G J W i) (hx : attached G U x)
    (h : (graph V E).Adj (active U) x y) : attached G U y := by
  obtain ⟨i, hi, hends⟩ := h
  have hm : i ∈ U := by simpa [active] using hi
  have hh := reach_mono G (show support i ⊆ bought U from Finset.subset_biUnion_of_mem support hm)
    (good i hm).2.2.2
  change i.ends = (x,y) ∨ i.ends = (y,x) at hends
  have path : Reach G (bought U) (x.getD i.site) (y.getD i.site) := by
    rcases hends with eq | eq
    · simpa only [eq] using hh
    · simpa only [eq] using reverse_reach hh
  cases y with
  | none => exact True.intro
  | some v =>
    cases x with
    | none =>
      have red : color i = true := by rcases hends with eq | eq <;> simp [color, eq]
      exact ⟨i.site, Finset.mem_image_of_mem Atom.site (Finset.mem_filter.mpr ⟨hm, red⟩), path⟩
    | some u =>
      obtain ⟨f, hf, route⟩ := hx
      exact ⟨f, hf, route.trans path⟩

theorem serve_from_root (good : ∀ i ∈ U, Good G J W i) {v : V}
    (h : Reach (graph V E) U none (some v)) :
    ∃ f ∈ opened U, Reach G (bought U) f v := by
  have lift {x : Option V} (path : Reach (graph V E) U none x) : attached G U x := by
    induction path with
    | refl => exact True.intro
    | tail _ step ih => exact attached_step good ih step
  exact lift h

/-- Connectivity alone is enough. Each client can use the last opening
on its witness walk. Several walks may use the same site. -/
theorem serve_union {k : ℕ} (good : ∀ i ∈ U, Good G J W i)
    (span : spans (graph V E) U (ground J)) (budget : (reds U).card ≤ k) :
    Served G J W k (bought U) (opened U) := by
  refine ⟨?_, Finset.card_image_le.trans budget, ?_⟩
  · intro f hf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hi
    exact (good i hm).2.2.1 hr
  · intro j hj
    exact serve_from_root good (span _ (Finset.mem_insert_self ..) _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hj)))

theorem tree_count (ht : Tree (graph V E) (ground J) U) : U.card = J.card := by
  have quota : Quota (graph V E) U (ground J) 1 := by
    refine ⟨{none}, ⟨?_, ?_, ?_⟩, Finset.card_singleton _⟩
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)
    · exact fun x hx => ⟨none, Finset.mem_singleton_self _, ht.2.2 x hx _ (Finset.mem_insert_self ..)⟩
    · intro a ha b hb _
      exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
  have ends (i : Atom V E) (hi : i ∈ U) : i.ends.1 ∈ ground J ∧ i.ends.2 ∈ ground J := by
    exact ⟨ht.2.1 (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_insert_self ..⟩),
      ht.2.1 (Finset.mem_biUnion.mpr ⟨i, hi,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)⟩
  obtain ⟨r, qr, count⟩ := forest_card_quota _ _ _ ht.1 ends
  have num : (ground J).card = J.card + 1 := by
    rw [ground, Finset.card_insert_of_notMem, clients,
      Finset.card_image_of_injective _ (Option.some_injective _)]
    simp [clients]
  rw [num, quota_unique _ qr quota] at count
  omega

theorem reds_of_subset {A : Finset (Atom V E)} (hs : U ⊆ A) :
    red (reds A) U = (reds U).card := by
  have eq : U ∩ reds A = reds U := by
    ext i
    simp only [reds, Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs h.1, h.2⟩⟩
  exact congrArg Finset.card eq

theorem reds_at_root (A U : Finset (Atom V E)) :
    atRoot (graph V E) none (reds A) U := by
  intro i hi
  have h := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
  simpa only [graph, color, Bool.or_eq_true, Option.isNone_iff_eq_none] using h

end KSum.Facility

/-!
# Accounting for the decoded lists and the seed

The bill counts support IDs once, and charges all red witness fees.
Opening a site only once can reduce the latter term. The seed bound
does not require disjoint supports or strictly positive prices.
-/

namespace KSum.Facility
open KSum.Balanced

variable {V E : Type} [DecidableEq V] [DecidableEq E]

private theorem image_cost {α β : Type} [DecidableEq β] (site : α → β)
    (s : Finset α) (φ : β → ℚ) (hφ : ∀ f, 0 ≤ φ f) :
    (∑ f ∈ s.image site, φ f) ≤ ∑ i ∈ s, φ (site i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.image_insert, Finset.sum_insert hi]
    by_cases old : site i ∈ s.image site
    · rw [Finset.insert_eq_of_mem old]
      exact ih.trans (le_add_of_nonneg_left (hφ _))
    · rw [Finset.sum_insert old]
      exact add_le_add_right ih _

omit [DecidableEq E] in
theorem dedup_fee (U : Finset (Atom V E)) (φ : V → ℚ) (hφ : ∀ f, 0 ≤ φ f) :
    (∑ f ∈ opened U, φ f) ≤ ∑ i ∈ U, opening φ i := by
  have hh := image_cost Atom.site (reds U) φ hφ
  unfold reds at hh
  rw [Finset.sum_filter] at hh
  exact hh

omit [DecidableEq V] in
theorem used_supports (U : Finset (Atom V E)) {es : List E} (he : ∀ e, e ∈ es) :
    bought U = es.toFinset.filter (fun e => (Ledger.users support U e).Nonempty) := by
  ext e
  simp only [bought, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset, he, true_and]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mp hi⟩

variable (es : List E) (js : List V) (c : E → ℚ) (φ : V → ℚ) (p : ℕ)
  (seed : List (Atom V E)) (menu : List (List (Atom V E)))

theorem decode_paid (he : ∀ e, e ∈ es) (hφ : ∀ f, 0 ≤ φ f) (l : List (Atom V E)) :
    physicalCost c φ (decode l).1.toFinset (decode l).2.toFinset ≤
      Search.paid (searchData es js c φ p seed menu) l := by
  rw [decode_edges, decode_sites, physicalCost, used_supports _ he, Finset.sum_filter]
  exact add_le_add_right (dedup_fee _ _ hφ) _

theorem decode_bill (he : ∀ e, e ∈ es) (hφ : ∀ f, 0 ≤ φ f) (l : List (Atom V E)) :
    (physicalCost c φ (decode l).1.toFinset (decode l).2.toFinset : ℝ) ≤
      Search.bill (searchData es js c φ p seed menu) l.toFinset := by
  rw [← Search.paid_cast]
  exact Rat.cast_le.mpr (decode_paid es js c φ p seed menu he hφ l)

theorem data_energy [Fintype E] (he : ∀ e, e ∈ es) (U : Finset (Atom V E)) :
    Search.energy (searchData es js c φ p seed menu) U = energy c φ U := by
  have eq : es.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun e => List.mem_toFinset.mpr (he e)
  simp only [Search.energy, searchData, eq, energy]

private theorem harmonic_le_nat (n : ℕ) : H n ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have one : (1 : ℝ) / ((n+1 : ℕ) : ℝ) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      simp
    rw [H_succ, Nat.cast_succ] at *
    exact add_le_add ih one

omit [DecidableEq V] in
private theorem uses_total (he : ∀ e, e ∈ es) (U : Finset (Atom V E)) :
    (∑ e ∈ es.toFinset, (c e : ℝ) * ((Ledger.users support U e).card : ℝ)) =
      ∑ i ∈ U, ∑ e ∈ support i, (c e : ℝ) := by
  calc
    _ = ∑ e ∈ es.toFinset, ∑ i ∈ U, if e ∈ support i then (c e : ℝ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro e _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro i _
      have eq : es.toFinset.filter (fun e => e ∈ support i) = support i := by
        ext e
        simp [he]
      rw [← Finset.sum_filter, eq]

/-- A minimum tree may be initialized by summing charges for its own
witnesses, even when two of them traverse the same physical edge. -/
theorem energy_le_charges (he : ∀ e, e ∈ es) (hc : ∀ e, 0 ≤ c e) (U : Finset (Atom V E)) :
    Search.energy (searchData es js c φ p seed menu) U ≤
      ((∑ i ∈ U, charge c φ i : ℚ) : ℝ) := by
  simp only [Search.energy, searchData, Ledger.energy, potential, charge, Rat.cast_sum, Rat.cast_add]
  rw [Finset.sum_add_distrib, ← uses_total es c he U]
  exact add_le_add_left (Finset.sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (harmonic_le_nat _) (Rat.cast_nonneg.mpr (hc e))) _

end KSum.Facility

/-!
# The decoded output of a fixed facility-count branch

All admissible states use only witnesses in the seed or in the menu.
This provenance lets us derive the lower bound in the search analysis
from optimality for real purchases and openings.
-/

namespace KSum.Facility
open KSum.Balanced

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable {G : Network V E} {es : List E} {js ws : List V} {c : E → ℚ} {φ : V → ℚ}
    {k q p n h : ℕ} {seed l : List (Atom V E)} {menu : List (List (Atom V E))}

theorem data_available :
    Search.available (searchData es js c φ p seed menu) seed =
      (seed ++ menu.flatten).toFinset := by
  rw [List.toFinset_append]
  rfl

theorem data_valid (es : List E) (c : E → ℚ) (φ : V → ℚ) (p : ℕ)
    (menu : List (List (Atom V E)))
    (tree : Tree (graph V E) (ground js.toFinset) seed.toFinset)
    (colorEq : (reds seed.toFinset).card = q) :
    Search.valid (searchData es js c φ p seed menu) q js.toFinset.card seed := by
  refine ⟨tree, ?_, tree_count tree⟩
  exact (reds_of_subset (A := (seed ++ menu.flatten).toFinset)
    (by rw [List.toFinset_append]; exact Finset.subset_union_left)).trans colorEq

theorem admitted_good
    (hs : ∀ i ∈ seed, Good G js.toFinset ws.toFinset i)
    (hm : ∀ b ∈ menu, ∀ i ∈ b, Good G js.toFinset ws.toFinset i)
    (hl : Search.Admitted (searchData es js c φ p seed menu) seed q n l) :
    ∀ i ∈ l.toFinset, Good G js.toFinset ws.toFinset i := by
  intro i hi
  have source := hl.2 hi
  rw [data_available] at source
  rcases List.mem_append.mp (List.mem_toFinset.mp source) with ho | hf
  · exact hs _ ho
  · obtain ⟨b, hb, hbi⟩ := List.mem_flatten.mp hf
    exact hm b hb i hbi

theorem admitted_served
    (hs : ∀ i ∈ seed, Good G js.toFinset ws.toFinset i)
    (hm : ∀ b ∈ menu, ∀ i ∈ b, Good G js.toFinset ws.toFinset i)
    (hq : q ≤ k)
    (hl : Search.Admitted (searchData es js c φ p seed menu) seed q n l) :
    Served G js.toFinset ws.toFinset k (decode l).1.toFinset (decode l).2.toFinset := by
  have sub := hl.2
  rw [data_available] at sub
  have count : (reds l.toFinset).card = q :=
    (reds_of_subset sub).symm.trans hl.1.2.1
  rw [decode_edges, decode_sites]
  exact serve_union (admitted_good hs hm hl) hl.1.1.2.2 (count.le.trans hq)

/-- The exact incumbent returned by the finite search, followed by the
union of physical supports and of sites. No data of an optimum is used. -/
def branch (es : List E) (js : List V) (c : E → ℚ) (φ : V → ℚ)
    (p h : ℕ) (seed : List (Atom V E)) (menu : List (List (Atom V E))) : List E × List V :=
  decode (Search.runCopied (searchData es js c φ p seed menu) seed h js.toFinset.card)

theorem branch_nodup (es : List E) (js : List V) (c : E → ℚ) (φ : V → ℚ)
    (p h : ℕ) (seed : List (Atom V E)) (menu : List (List (Atom V E))) :
    (branch es js c φ p h seed menu).1.Nodup ∧ (branch es js c φ p h seed menu).2.Nodup :=
  decode_nodup _

/-- Correctness for every feasible guess, independently of its quality. -/
theorem branch_served (es : List E) (c : E → ℚ) (φ : V → ℚ) (p h : ℕ)
    (hs : ∀ i ∈ seed, Good G js.toFinset ws.toFinset i)
    (hm : ∀ b ∈ menu, ∀ i ∈ b, Good G js.toFinset ws.toFinset i)
    (tree : Tree (graph V E) (ground js.toFinset) seed.toFinset)
    (colorEq : (reds seed.toFinset).card = q) (hq : q ≤ k) :
    Served G js.toFinset ws.toFinset k (branch es js c φ p h seed menu).1.toFinset
      (branch es js c φ p h seed menu).2.toFinset :=
  admitted_served hs hm hq
    (Search.runCopied_admitted _ (data_valid es c φ p menu tree colorEq) h)

variable {Y : Finset (Atom V E)} {P : Finset (Finset (Atom V E))}

/-- Convert a comparison expressed using the red set of its own tree
and all physical edge IDs to the data table used by the algorithm. -/
theorem data_comparison [Fintype E] (es : List E) (seed : List (Atom V E))
    (he : ∀ e, e ∈ es) {bound : ℝ}
    (ht : Tree (graph V E) (ground js.toFinset) Y) (hy : (reds Y).card = q)
    (hp : Pieces (graph V E) (reds Y) p Y P)
    (ho : ∀ C ∈ P, ∃ b ∈ menu, b.toFinset = C)
    (hc : (∑ C ∈ P, energy c φ C) ≤ bound) :
    Search.Comparison (searchData es js c φ p seed menu) none q bound Y P := by
  have sub : Y ⊆ (seed ++ menu.flatten).toFinset := by
    rw [← hp.cover]
    apply Finset.biUnion_subset_iff_forall_subset.mpr
    intro C hC i hi
    obtain ⟨b, hb, rfl⟩ := ho C hC
    exact List.mem_toFinset.mpr (List.mem_append_right _
      (List.mem_flatten.mpr ⟨b, hb, List.mem_toFinset.mp hi⟩))
  refine ⟨ht, (reds_of_subset sub).trans hy, reds_at_root _ _, ?_, ho, ?_⟩
  · refine ⟨hp.cover, hp.disjoint, hp.nonempty, hp.connected, hp.size, ?_⟩
    intro C hC
    have subC : C ⊆ Y := by
      rw [← hp.cover]
      exact Finset.subset_biUnion_of_mem id hC
    exact (reds_of_subset (subC.trans sub)).le.trans
      ((reds_of_subset subC).symm.le.trans (hp.color C hC))
  · simp only [data_energy es js c φ p seed menu he]
    exact hc

/-- Optimality is used only at the level of actual purchased edge IDs
and distinct facilities. Every possible search state decodes to one. -/
theorem admitted_lower {opt : ℝ} (he : ∀ e, e ∈ es) (hφ : ∀ f, 0 ≤ φ f)
    (hs : ∀ i ∈ seed, Good G js.toFinset ws.toFinset i)
    (hm : ∀ b ∈ menu, ∀ i ∈ b, Good G js.toFinset ws.toFinset i) (hq : q ≤ k)
    (lower : ∀ F O, Served G js.toFinset ws.toFinset k F O →
      opt ≤ (physicalCost c φ F O : ℝ))
    (hl : Search.Admitted (searchData es js c φ p seed menu) seed q n l) :
    opt ≤ Search.bill (searchData es js c φ p seed menu) l.toFinset :=
  (lower _ _ (admitted_served hs hm hq hl)).trans (decode_bill es js c φ p seed menu he hφ l)

/-- The good-count branch, stated directly for the physical purchase.
The comparison, the seed bound and the physical optimum must use the
same connection and opening components C and F. -/
theorem branch_guarantee {C F ε : ℝ}
    (hx : Search.ExchangeTheorem
      (Search.copies (searchData es js c φ p seed menu) js.toFinset.card) none)
    (he : ∀ e, e ∈ es) (hc : ∀ e, 0 ≤ c e) (hφ : ∀ f, 0 ≤ φ f)
    (hs : ∀ i ∈ seed, Good G js.toFinset ws.toFinset i)
    (hm : ∀ b ∈ menu, ∀ i ∈ b, Good G js.toFinset ws.toFinset i)
    (tree : Tree (graph V E) (ground js.toFinset) seed.toFinset)
    (colorEq : (reds seed.toFinset).card = q) (hq : q ≤ k)
    (hy : Search.Comparison (searchData es js c φ p seed menu) none q
      (Real.log 4 * (1 + 1 / (h : ℝ)) * C + F) Y P)
    (hh : 0 < h) (hj : js.toFinset.Nonempty) (hC : 0 ≤ C) (hε : 8 ≤ (h : ℝ) * ε)
    (start : ((∑ i ∈ seed.toFinset, charge c φ i : ℚ) : ℝ) ≤ 2 * C + F)
    (lower : ∀ B O, Served G js.toFinset ws.toFinset k B O →
      C + F ≤ (physicalCost c φ B O : ℝ)) :
    let z := branch es js c φ p h seed menu
    z.1.Nodup ∧ z.2.Nodup ∧ Served G js.toFinset ws.toFinset k z.1.toFinset z.2.toFinset ∧
      (physicalCost c φ z.1.toFinset z.2.toFinset : ℝ) ≤ (Real.log 4 + ε) * C + F := by
  have hz := data_valid es c φ p menu tree colorEq
  have initial := (energy_le_charges es js c φ p seed menu he hc seed.toFinset).trans start
  obtain ⟨ad, hb⟩ := Search.runCopied_guarantee _ hx hz (Finset.mem_insert_self ..)
    (reds_at_root _ _) (fun e _ => hc e) hy hh (Finset.card_pos.mpr hj) hC hε initial
    (fun _ hl => admitted_lower he hφ hs hm hq lower hl)
  have nd := branch_nodup es js c φ p h seed menu
  exact ⟨nd.1, nd.2, admitted_served hs hm hq ad,
    (decode_bill es js c φ p seed menu he hφ _).trans hb⟩

end KSum.Facility

/-!
# Counting occurrences before taking unions

A comparison initially consists of a list of blocks. Its edge budget,
red count and price are added with multiplicity. Only after proving
global connectivity will we pass to a set of pairwise disjoint blocks.
-/

namespace KSum.Facility.Pack
open KSum.Balanced Physical FacilityDecomp

variable {V E : Type} [DecidableEq V] [DecidableEq E]

abbrev Blocks (V E : Type) := List (Finset (Atom V E))

def edges (L : Blocks V E) : Finset (Atom V E) := edgeUnion L.toFinset

theorem edges_cons (C : Finset (Atom V E)) (L : Blocks V E) :
    edges (C :: L) = C ∪ edges L := by
  rw [edges, List.toFinset_cons, edgeUnion, Finset.biUnion_insert]
  rfl

theorem edges_append (L D : Blocks V E) : edges (L ++ D) = edges L ∪ edges D := by
  rw [edges, List.toFinset_append, edgeUnion, Finset.union_biUnion]
  rfl

theorem edges_single (C : Finset (Atom V E)) : edges [C] = C := by
  simp [edges, edgeUnion]

theorem sub {C : Finset (Atom V E)} {L : Blocks V E} (hc : C ∈ L) : C ⊆ edges L :=
  Finset.subset_biUnion_of_mem id (List.mem_toFinset.mpr hc)

theorem total_le (L : Blocks V E) :
    (edges L).card ≤ (L.map Finset.card).sum := by
  induction L with
  | nil => simp [edges, edgeUnion]
  | cons C L ih =>
    rw [edges_cons, List.map_cons, List.sum_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Equality in the occurrence bound forces disjointness. Nonempty
blocks then ensure that no block has been repeated either. -/
theorem exact_union {L : Blocks V E} (nonempty : ∀ C ∈ L, C.Nonempty)
    (noLoss : (L.map Finset.card).sum ≤ (edges L).card) :
    L.Nodup ∧ (L.toFinset : Set (Finset (Atom V E))).PairwiseDisjoint id := by
  induction L with
  | nil => simp [Set.pairwiseDisjoint_empty]
  | cons C L ih =>
    rw [List.map_cons, List.sum_cons, edges_cons] at noLoss
    have upper := Finset.card_union_le C (edges L)
    have lower := total_le L
    have hd : Disjoint C (edges L) := Finset.card_union_eq_card_add_card.mp (by omega)
    obtain ⟨nd, dp⟩ := ih (fun D hD => nonempty D (List.mem_cons_of_mem _ hD)) (by omega)
    have nf : C ∉ L := by
      intro hc
      obtain ⟨i, hi⟩ := nonempty C List.mem_cons_self
      exact Finset.disjoint_left.mp hd hi (sub hc hi)
    refine ⟨List.nodup_cons.mpr ⟨nf, nd⟩, ?_⟩
    rw [List.toFinset_cons, Finset.coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨dp, fun D hD _ => hd.mono_right (sub (List.mem_toFinset.mp hD))⟩

theorem red_union {L : Blocks V E} (nd : L.Nodup)
    (disj : (L.toFinset : Set (Finset (Atom V E))).PairwiseDisjoint id) :
    (reds (edges L)).card = (L.map (fun C => (reds C).card)).sum := by
  have dr : (L.toFinset : Set (Finset (Atom V E))).PairwiseDisjoint reds := by
    intro C hc D hd hne
    exact (disj hc hd hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have eq : reds (edges L) = L.toFinset.biUnion reds := by
    unfold edges edgeUnion reds
    rw [Finset.filter_biUnion]
    rfl
  rw [eq, Finset.card_biUnion dr, List.sum_toFinset _ nd]

structure Ready (M : List (List (Atom V E))) (C : Finset (Atom V E)) : Prop where
  fromMenu : ∃ l ∈ M, l.toFinset = C
  connected : block (graph V E) C
  color : (reds C).card ≤ 1

variable [Fintype E]

structure Account (M : List (List (Atom V E))) (c : E → ℚ) (φ : V → ℚ)
    (n q : ℕ) (a : ℝ) (L : Blocks V E) : Prop where
  each : ∀ C ∈ L, Ready M C
  size : (L.map Finset.card).sum ≤ n
  color : (L.map (fun C => (reds C).card)).sum = q
  price : (L.map (energy c φ)).sum ≤ a

variable {G : Network V E} {M : List (List (Atom V E))} {c : E → ℚ} {φ : V → ℚ}
    {J W : Finset V} {L D : Blocks V E} {n q n' q' : ℕ} {a b : ℝ}

theorem Account.append (s : Account M c φ n q a L) (t : Account M c φ n' q' b D) :
    Account M c φ (n+n') (q+q') (a+b) (L ++ D) := by
  constructor
  · intro C h
    exact (List.mem_append.mp h).elim (s.each C) (t.each C)
  · rw [List.map_append, List.sum_append]
    exact Nat.add_le_add s.size t.size
  · rw [List.map_append, List.sum_append, s.color, t.color]
  · rw [List.map_append, List.sum_append]
    exact add_le_add s.price t.price

theorem Account.empty : Account M c φ 0 0 0 [] :=
  ⟨by simp, le_rfl, rfl, le_rfl⟩

theorem Account.singleton {C : Finset (Atom V E)} {K : Finset V} {f : Option V}
    (o : Offers G J W c φ M K f a C) :
    Account M c φ (K.card - if f.isSome then 0 else 1) (if f.isSome then 1 else 0)
      (Real.log 4 * a + (f.map (fun v => (φ v : ℝ))).getD 0) [C] := by
  constructor
  · intro B hb
    rw [List.mem_singleton.mp hb]
    refine ⟨o.menuItem, ?_, o.redCount.le.trans ?_⟩
    · exact fun _ hx _ hy => o.connected _ (o.inside hx) _ (o.inside hy)
    · split <;> decide
  · simpa using o.count
  · simpa using o.redCount
  · simpa using o.bound

end KSum.Facility.Pack

/-!
# Realizing the connected bands of each site

Each selected site contributes one head block and its ordinary tail.
Sharing customer labels suffices for global connectivity. There is no
need to guess which witnesses the anchor algorithm will generate.
-/

namespace KSum.Facility.Pack
open KSum.Balanced Physical FacilityDecomp BTree

variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {J W K : Finset V} {M : List (List (Atom V E))}
    {c : E → ℚ} {φ : V → ℚ} {f : V} {s : Segment V} {h : ℕ} {L : Blocks V E}

private theorem travel {x y : V} (hl : Linked s.trees x y)
    (conn : ∀ p ∈ s.trees, spans (graph V E) (edges L) (clients p.labels.toFinset)) :
    Reach (graph V E) (edges L) (some x) (some y) := by
  induction hl with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨p, hp, hx, hy⟩ := step
    exact ih.trans (conn p hp _ (Finset.mem_image_of_mem some (List.mem_toFinset.mpr hx))
      _ (Finset.mem_image_of_mem some (List.mem_toFinset.mpr hy)))

variable [Fintype E]

private theorem tails (ps : List (BTree V)) (nd : ∀ p ∈ ps, p.labels.Nodup)
    (offers : ∀ p ∈ ps, ∃ C, Offers G J W c φ M p.labels.toFinset none p.cost C) :
    ∃ D : Blocks V E,
      Account M c φ (ps.map blue).sum 0 (Real.log 4 * (ps.map cost).sum) D ∧
      ∀ p ∈ ps, spans (graph V E) (edges D) (clients p.labels.toFinset) := by
  induction ps with
  | nil => exact ⟨[], by simpa using (Account.empty (M := M) (c := c) (φ := φ)), by simp⟩
  | cons t ts ih =>
    obtain ⟨C, o⟩ := offers t List.mem_cons_self
    obtain ⟨D, ad, cd⟩ := ih (fun p hp => nd p (List.mem_cons_of_mem _ hp))
      (fun p hp => offers p (List.mem_cons_of_mem _ hp))
    have ac : Account M c φ (blue t) 0 (Real.log 4 * t.cost) [C] := by
      simpa [blue, List.toFinset_card_of_nodup (nd t List.mem_cons_self)] using
        Account.singleton o
    refine ⟨C :: D, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add]
      exact ac.append ad
    · intro p hp x hx y hy
      rw [edges_cons]
      rcases List.mem_cons.mp hp with rfl | h
      · exact reach_mono _ Finset.subset_union_left (o.connected x hx y hy)
      · exact reach_mono _ Finset.subset_union_right (cd p h x hx y hy)

/-- After one site has been processed every customer in its component
can reach the virtual root. The bound on atom count includes the one
red link, even when the customer part of the head is a single leaf. -/
theorem site (v : s.Valid G (fun e => (c e : ℝ)) h f K)
    (head : ∃ B, Offers G J W c φ M s.head.labels.toFinset (some f)
      (s.stem + s.head.cost) B)
    (tail : ∀ t ∈ s.tail, ∃ B, Offers G J W c φ M t.labels.toFinset none t.cost B) :
    ∃ D : Blocks V E, Account M c φ K.card 1 (Real.log 4 * s.price + (φ f : ℝ)) D ∧
      ∀ j ∈ K, Reach (graph V E) (edges D) (some j) none := by
  obtain ⟨B, o⟩ := head
  obtain ⟨D, ad, cd⟩ := tails s.tail
    (fun p hp => (v.each p (List.mem_cons_of_mem _ hp)).distinct) tail
  have ab : Account M c φ s.head.labels.length 1
      (Real.log 4 * (s.stem + s.head.cost) + (φ f : ℝ)) [B] := by
    simpa [List.toFinset_card_of_nodup (v.each s.head List.mem_cons_self).distinct] using
      Account.singleton o
  have len : s.head.labels.length + (s.tail.map blue).sum = K.card := by
    have cnt := v.count
    simp only [Segment.count, Segment.trees, List.map_cons, List.sum_cons, blue] at cnt
    have hpos := labels_pos s.head
    omega
  have price : Real.log 4 * s.price + (φ f : ℝ) =
      Real.log 4 * (s.stem + s.head.cost) + (φ f : ℝ) +
      Real.log 4 * (s.tail.map cost).sum := by
    rw [Segment.price, Segment.trees, List.map_cons, List.sum_cons]
    ring
  refine ⟨B :: D, ?_, ?_⟩
  · rw [← len, price]
    exact ab.append ad
  · intro j hj
    have conn (p : BTree V) (hp : p ∈ s.trees) :
        spans (graph V E) (edges (B :: D)) (clients p.labels.toFinset) := by
      intro x hx y hy
      rw [edges_cons]
      rcases List.mem_cons.mp hp with rfl | ht
      · exact reach_mono _ Finset.subset_union_left
          (o.connected x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      · exact reach_mono _ Finset.subset_union_right (cd p ht x hx y hy)
    have access : Reach (graph V E) B (some s.head.rep) none :=
      o.connected _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
        (List.mem_toFinset.mpr s.head.rep_mem))) _ (Finset.mem_insert_self ..)
    exact (travel (v.linked j hj) conn).trans
      (reach_mono _ (sub List.mem_cons_self) access)

/-- Sum the occurrence ledgers over sites before discarding any repeated
IDs. Connectivity is monotone under insertion of the other sites. -/
theorem combineSites (R : Finset V) (groups : V → Finset V) (price : V → ℝ)
    (one : ∀ f ∈ R, ∃ D : Blocks V E,
      Account M c φ (groups f).card 1 (price f) D ∧
      ∀ j ∈ groups f, Reach (graph V E) (edges D) (some j) none) :
    ∃ L : Blocks V E, Account M c φ (∑ f ∈ R, (groups f).card) R.card (∑ f ∈ R, price f) L ∧
      ∀ f ∈ R, ∀ j ∈ groups f, Reach (graph V E) (edges L) (some j) none := by
  induction R using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty]
    exact ⟨[], Account.empty, by simp⟩
  | @insert f R hf ih =>
    obtain ⟨L, al, cl⟩ := ih (fun g hg => one g (Finset.mem_insert_of_mem hg))
    obtain ⟨D, ad, cd⟩ := one f (Finset.mem_insert_self ..)
    refine ⟨D ++ L, ?_, ?_⟩
    · rw [Finset.sum_insert hf, Finset.sum_insert hf, Finset.card_insert_of_notMem hf,
        Nat.add_comm R.card 1]
      exact ad.append al
    · intro g hg j hj
      rw [edges_append]
      rcases Finset.mem_insert.mp hg with rfl | h
      · exact reach_mono _ Finset.subset_union_left (cd j hj)
      · exact reach_mono _ Finset.subset_union_right (cl g h j hj)

end KSum.Facility.Pack

/-!
# A single comparison tree for the hard facility budget

Connectivity forces the full count of client-plus-root tree edges.
Thus all block occurrences already have disjoint edge IDs; this is
independent of whether their physical support sets overlap. The resulting
tree has exactly the retained site count in red, and the opening sum is
charged once per retained site.
-/

namespace KSum.Facility
open KSum.Balanced Physical FacilityDecomp

variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {es : List E} {vs js ws : List V} {c : E → ℚ} {φ : V → ℚ}
    {h k : ℕ} {F : Finset E} {O R : Finset V} {K : V → Finset V}
    {S : V → Segment V}

namespace Pack

private theorem reverse {A : Finset (Atom V E)} {x y : Option V}
    (r : Reach (graph V E) A x y) : Reach (graph V E) A y x := by
  induction r with
  | refl => exact .refl
  | tail _ hs ih => exact .trans (.tail .refl ((graph V E).adj_symm hs)) ih

/-- A spanning subforest must already use as many IDs as allowed to
the union. This proves acyclicity of the actual union, not a substitute
with possibly fewer red edges. -/
private theorem full_tree {J : Finset V} {A : Finset (Atom V E)}
    (inside : nodes (graph V E) A ⊆ ground J) (size : A.card ≤ J.card)
    (reaches : ∀ j ∈ J, Reach (graph V E) A (some j) none) :
    Tree (graph V E) (ground J) A := by
  have root (v : Option V) (hv : v ∈ ground J) : Reach (graph V E) A v none := by
    rcases Finset.mem_insert.mp hv with rfl | hm
    · exact .refl
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    exact reaches j hj
  obtain ⟨B, hb, hf, hr⟩ := forest_spanning (graph V E) A
  have small : Tree (graph V E) (ground J) B := by
    refine ⟨hf, ?_, fun u hu v hv => (hr _ _).mpr ((root u hu).trans (reverse (root v hv)))⟩
    intro v hv
    obtain ⟨i, hi, hv'⟩ := Finset.mem_biUnion.mp hv
    exact inside (Finset.mem_biUnion.mpr ⟨i, hb hi, hv'⟩)
  have heq : B = A := Finset.eq_of_subset_of_card_le hb (size.trans (tree_count small).symm.le)
  exact heq ▸ small

variable {L : Blocks V E} {q : ℕ} {amount cap : ℝ} [Fintype E]

theorem finish (he : ∀ e, e ∈ es)
    (ac : Account (menu G es c vs js ws h) c φ js.toFinset.card q amount L)
    (reaches : ∀ j ∈ js.toFinset, Reach (graph V E) (edges L) (some j) none)
    (budget : amount ≤ cap) (seed : List (Atom V E)) :
    Search.Comparison (searchData es js c φ (2^h) seed (menu G es c vs js ws h))
      none q cap (edges L) L.toFinset := by
  have valid (C : Finset (Atom V E)) (hc : C ∈ L.toFinset) :=
    ac.each C (List.mem_toFinset.mp hc)
  have origin (C : Finset (Atom V E)) (hc : C ∈ L.toFinset) := (valid C hc).fromMenu
  have inside : nodes (graph V E) (edges L) ⊆ ground js.toFinset := by
    intro x hx
    obtain ⟨i, hi, hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨C, hc, hic⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨l, hl, rfl⟩ := origin C hc
    have good := menu_good hl i (List.mem_toFinset.mp hic)
    rcases Finset.mem_insert.mp hx' with heq | heq
    · exact heq.symm ▸ good.1
    · exact (Finset.mem_singleton.mp heq).symm ▸ good.2.1
  have ht := full_tree inside ((total_le L).trans ac.size) reaches
  have hn (C : Finset (Atom V E)) (hc : C ∈ L.toFinset) : C.Nonempty := by
    obtain ⟨l, hl, rfl⟩ := origin C hc
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil l
      (List.length_pos_iff.mp (menu_arity hl).1)
    exact ⟨i, List.mem_toFinset.mpr hi⟩
  obtain ⟨nd, disjoint⟩ := exact_union (L := L)
    (fun C hC => hn C (List.mem_toFinset.mpr hC)) (ac.size.trans (tree_count ht).symm.le)
  have pieces : Pieces (graph V E) (reds (edges L)) (2^h) (edges L) L.toFinset := by
    refine ⟨rfl, disjoint, hn, fun C hc => (valid C hc).connected, ?_, ?_⟩
    · intro C hc
      obtain ⟨l, hl, rfl⟩ := origin C hc
      exact (List.toFinset_card_le _).trans (menu_arity hl).2
    · intro C hc
      rw [reds_of_subset (sub (List.mem_toFinset.mp hc))]
      exact (valid C hc).color
  refine data_comparison es seed he ht ((red_union nd disjoint).trans ac.color) pieces origin ?_
  rw [List.sum_toFinset _ nd]
  exact ac.price.trans budget

end Pack

/-- From the original comparison solution and its normalized bands to
the exact comparison certificate for the actual search. There are no
assumptions on the starting witness list and no guessed exchange sets. -/
theorem packed [Fintype E] (hc : ∀ e, 0 ≤ c e) (hf : ∀ f, 0 ≤ φ f)
    (he : ∀ e, e ∈ es) (hv : ∀ v, v ∈ vs)
    (sv : Served G js.toFinset ws.toFinset k F O)
    (u : Assignment G F js.toFinset O R K)
    (hs : ∀ f ∈ R, (S f).Valid G (fun e => (c e : ℝ)) h f (K f))
    (hb : (∑ f ∈ R, (S f).price) ≤
      (1 + 1 / (h : ℝ)) * bill (fun e => (c e : ℝ)) F)
    (seed : List (Atom V E)) :
    ∃ Y P, Search.Comparison (searchData es js c φ (2^h) seed (menu G es c vs js ws h))
      none R.card (Real.log 4 * (1 + 1 / (h : ℝ)) * bill (fun e => (c e : ℝ)) F +
        ∑ f ∈ O, (φ f : ℝ)) Y P := by
  let price (f : V) := Real.log 4 * (S f).price + (φ f : ℝ)
  have one (f : V) (hr : f ∈ R) :
      ∃ D : Pack.Blocks V E, Pack.Account (menu G es c vs js ws h) c φ
          (K f).card 1 (price f) D ∧
        ∀ j ∈ K f, Reach (graph V E) (Pack.edges D) (some j) none := by
    have hj : K f ⊆ js.toFinset := fun _ hm => ((u.clients f hr _).mp hm).1
    obtain ⟨head, tail⟩ := menu_segment hc he hv φ (hs f hr) hj (sv.1 (u.subset hr))
    exact Pack.site (hs f hr) head tail
  obtain ⟨L, ac, reaches⟩ := Pack.combineSites R K price one
  rw [u.total] at ac
  refine ⟨_, _, Pack.finish he ac ?_ ?_ seed⟩
  · intro j hj
    rw [← u.cover] at hj
    obtain ⟨f, hr, hjf⟩ := Finset.mem_biUnion.mp hj
    exact reaches f hr j hjf
  · unfold price
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hb log_four_bounds.1)
      (u.fees _ (fun f _ => Rat.cast_nonneg.mpr (hf f)))

end KSum.Facility

/-!
# Solving all exact-count branches

Every trial count is at most the number of distinct clients, the
number of sites and the budget. A successful trial supplies an initial
tree. Select a returned solution by its actual rational purchase price
after removing duplicate site and edge IDs.
-/

namespace KSum.Facility

open KSum.Balanced

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- The optimum is over physical edge sets and actual sites. -/
def PhysicalOpt (G : Network V E) (J W : Finset V) (c : E → ℚ) (φ : V → ℚ) (k : ℕ)
    (F : Finset E) (O : Finset V) : Prop :=
  Served G J W k F O ∧
    ∀ B U, Served G J W k B U → physicalCost c φ F O ≤ physicalCost c φ B U

private theorem minimize {α : Type} (pool : Finset α) (P : α → Prop) (cost : α → ℚ)
    (cov : ∀ d, P d → d ∈ pool) (feas : ∃ d, P d) :
    ∃ d, P d ∧ ∀ e, P e → cost d ≤ cost e := by
  classical
  obtain ⟨d, hd⟩ := feas
  obtain ⟨x, hx, best⟩ := Finset.exists_min_image (pool.filter P) cost
    ⟨d, Finset.mem_filter.mpr ⟨cov d hd, hd⟩⟩
  exact ⟨x, (Finset.mem_filter.mp hx).2, fun e he =>
    best e (Finset.mem_filter.mpr ⟨cov e he, he⟩)⟩

omit [DecidableEq V] in
/-- This finite minimization is used only to show that the comparison
quantifier on feasible inputs is nonvacuous. -/
theorem optimum_exists {G : Network V E} {J W : Finset V} {k : ℕ} {es : List E}
    (c : E → ℚ) (φ : V → ℚ) (all : ∀ e, e ∈ es)
    (feas : ∃ F O, Served G J W k F O) :
    ∃ F O, PhysicalOpt G J W c φ k F O := by
  obtain ⟨F, O, h⟩ := feas
  have eligible (d : Finset E × Finset V) (hd : Served G J W k d.1 d.2) :
      d ∈ es.toFinset.powerset ×ˢ W.powerset :=
    Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr fun e _ => List.mem_toFinset.mpr (all e),
      Finset.mem_powerset.mpr hd.1⟩
  obtain ⟨d, hd, best⟩ := minimize (es.toFinset.powerset ×ˢ W.powerset)
    (fun z => Served G J W k z.1 z.2) (fun z => physicalCost c φ z.1 z.2)
    eligible ⟨(F,O), h⟩
  exact ⟨d.1, d.2, hd, fun B U hu => best (B,U) hu⟩

def outcomeCost (c : E → ℚ) (φ : V → ℚ) (z : List E × List V) :=
  physicalCost c φ z.1.toFinset z.2.toFinset

/-- An empty list of feasible counts signals infeasibility. -/
def select (c : E → ℚ) (φ : V → ℚ) : List (List E × List V) → Option (List E × List V)
  | [] => none
  | z :: rest => some (Best.choose (outcomeCost c φ) z rest)

def countLimit (js ws : List V) (k : ℕ) := min k (min js.toFinset.card ws.toFinset.card)

def starts (G : Network V E) (es : List E) (c : E → ℚ) (φ : V → ℚ)
    (js ws : List V) (k : ℕ) : List (List (Atom V E)) :=
  (List.range (countLimit js ws k + 1)).filterMap (seed G es c φ js ws)

/-- Build a single common menu only after seeing a successful seed. -/
def trials (G : Network V E) (es : List E) (c : E → ℚ) (φ : V → ℚ)
    (vs js ws : List V) (k h : ℕ) : List (List E × List V) :=
  match starts G es c φ js ws k with
  | [] => []
  | z :: rest =>
    let blocks := menu G es c vs js ws h
    (z :: rest).map fun fs => branch es js c φ (2^h) h fs blocks

/-- The zero-client solution needs neither a seed nor an open site. -/
def solveAt (G : Network V E) (es : List E) (c : E → ℚ) (φ : V → ℚ)
    (vs js ws : List V) (k h : ℕ) : Option (List E × List V) :=
  if js.toFinset = ∅ then some ([], [])
  else select c φ (trials G es c φ vs js ws k h)

/-- Extend fees by zero off the candidate list, where the input gives no
information and a feasible solution cannot open anything. -/
def feesOn (ws : List V) (φ : V → ℚ) (v : V) : ℚ := if v ∈ ws then φ v else 0

/-- The deterministic solver for rational precision a/b. -/
def solve (G : Network V E) (es : List E) (c : E → ℚ) (φ : V → ℚ)
    (vs js ws : List V) (k a b : ℕ) : Option (List E × List V) :=
  solveAt G es c (feesOn ws φ) vs js ws k (horizon a b)

variable {G : Network V E} {es : List E} {c : E → ℚ} {φ : V → ℚ} {vs js ws : List V}
    {k h a b q : ℕ} {z : List E × List V} {fs : List (Atom V E)}

theorem select_some {l : List (List E × List V)} (hs : select c φ l = some z) :
    z ∈ l ∧ ∀ y ∈ l, outcomeCost c φ z ≤ outcomeCost c φ y := by
  cases l with
  | nil => contradiction
  | cons w l =>
    simp only [select, Option.some.injEq] at hs
    subst z
    obtain ⟨hm, hmin, rest⟩ := Best.choose_spec (outcomeCost c φ) w l
    exact ⟨List.mem_cons.mpr hm, List.forall_mem_cons.mpr ⟨hmin, rest⟩⟩

theorem select_none {l : List (List E × List V)} :
    select c φ l = none ↔ l = [] := by
  cases l <;> simp [select]

theorem mem_starts :
    fs ∈ starts G es c φ js ws k ↔
      ∃ q ≤ countLimit js ws k, seed G es c φ js ws q = some fs := by
  simp only [starts, List.mem_filterMap, List.mem_range, Nat.lt_succ_iff]

theorem trials_eq (G : Network V E) (es : List E) (c : E → ℚ) (φ : V → ℚ)
    (vs js ws : List V) (k h : ℕ) :
    trials G es c φ vs js ws k h = (starts G es c φ js ws k).map
      (fun fs => branch es js c φ (2^h) h fs (menu G es c vs js ws h)) := by
  unfold trials
  cases starts G es c φ js ws k <;> rfl

theorem trials_length (G : Network V E) (es : List E) (c : E → ℚ) (φ : V → ℚ)
    (vs js ws : List V) (k h : ℕ) :
    (trials G es c φ vs js ws k h).length ≤ countLimit js ws k + 1 := by
  rw [trials_eq, List.length_map]
  simpa only [starts, List.length_range] using List.length_filterMap_le (seed G es c φ js ws) (List.range (countLimit js ws k + 1))

theorem trial_of_seed (vs : List V) (h : ℕ) (hq : q ≤ countLimit js ws k)
    (hs : seed G es c φ js ws q = some fs) :
    branch es js c φ (2^h) h fs (menu G es c vs js ws h) ∈ trials G es c φ vs js ws k h := by
  rw [trials_eq]
  exact List.mem_map_of_mem (mem_starts.mpr ⟨q, hq, hs⟩)

theorem solveAt_min (hj : js.toFinset.Nonempty)
    (hz : solveAt G es c φ vs js ws k h = some z)
    (hq : q ≤ countLimit js ws k) (hs : seed G es c φ js ws q = some fs) :
    outcomeCost c φ z ≤ outcomeCost c φ (branch es js c φ (2^h) h fs (menu G es c vs js ws h)) := by
  rw [solveAt, ite_eq_right hj.ne_empty] at hz
  exact (select_some hz).2 _ (trial_of_seed vs h hq hs)

omit [DecidableEq V] in
theorem empty_served (G : Network V E) (W : Finset V) (k : ℕ) :
    Served G ∅ W k ∅ ∅ := by simp [Served]

/-- All trials, regardless of the guess, decode to legitimate physical
solutions. A copied red attachment need not open a new site. -/
theorem solveAt_some (hc : ∀ e, 0 ≤ c e) (he : ∀ e, e ∈ es)
    (hz : solveAt G es c φ vs js ws k h = some z) :
    z.1.Nodup ∧ z.2.Nodup ∧ Served G js.toFinset ws.toFinset k z.1.toFinset z.2.toFinset := by
  let _ : Fintype E := ⟨es.toFinset, fun e => List.mem_toFinset.mpr (he e)⟩
  unfold solveAt at hz
  split at hz
  · rename_i hj
    obtain rfl := Option.some.inj hz
    rw [hj]
    exact ⟨List.nodup_nil, List.nodup_nil, empty_served _ _ _⟩
  · have hm := (select_some hz).1
    rw [trials_eq] at hm
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    obtain ⟨q, hq, hs⟩ := mem_starts.mp hl
    obtain ⟨_, _, good, tree, colorEq, _⟩ := seed_spec hc hs
    have nd := branch_nodup es js c φ (2^h) h l (menu G es c vs js ws h)
    exact ⟨nd.1, nd.2, branch_served es c φ (2^h) h
      (fun i hi => good i (List.mem_toFinset.mpr hi)) (fun _ hb => menu_good hb) tree colorEq
      (hq.trans (min_le_left ..))⟩

theorem solveAt_none_iff (hc : ∀ e, 0 ≤ c e) (hf : ∀ f, 0 ≤ φ f) (he : ∀ e, e ∈ es) :
    solveAt G es c φ vs js ws k h = none ↔ ¬ ∃ F O, Served G js.toFinset ws.toFinset k F O := by
  let _ : Fintype E := ⟨es.toFinset, fun e => List.mem_toFinset.mpr (he e)⟩
  constructor
  · rintro no ⟨F, O, sv⟩
    obtain ⟨q, hq, _, l, hs, _⟩ := seed_of_served hc hf he sv
    have entry := trial_of_seed vs h hq hs
    unfold solveAt at no
    split at no
    · contradiction
    · rw [select_none.mp no] at entry
      exact List.not_mem_nil entry
  · intro infeasible
    cases hz : solveAt G es c φ vs js ws k h with
    | none => rfl
    | some l => exact (infeasible ⟨_, _, (solveAt_some hc he hz).2.2⟩).elim

omit [DecidableEq E] in
theorem feesOn_nonneg (hf : ∀ f ∈ ws.toFinset, 0 ≤ φ f) : ∀ v, 0 ≤ feesOn ws φ v := by
  intro v
  unfold feesOn
  split
  · exact hf v (List.mem_toFinset.mpr ‹_›)
  · exact le_rfl

theorem solve_none_iff (hc : ∀ e, 0 ≤ c e) (hf : ∀ f ∈ ws.toFinset, 0 ≤ φ f)
    (he : ∀ e, e ∈ es) :
    solve G es c φ vs js ws k a b = none ↔ ¬ ∃ F O, Served G js.toFinset ws.toFinset k F O :=
  solveAt_none_iff hc (feesOn_nonneg hf) he

theorem solve_some (hc : ∀ e, 0 ≤ c e) (he : ∀ e, e ∈ es)
    (hz : solve G es c φ vs js ws k a b = some z) :
    z.1.Nodup ∧ z.2.Nodup ∧ Served G js.toFinset ws.toFinset k z.1.toFinset z.2.toFinset :=
  solveAt_some hc he hz

end KSum.Facility

/-!
# Comparing a successful trial with the same physical optimum

The comparison tree need not be disjoint from the initial one. The
search constructs and later removes tags internally. F2 discharges the
exchange hypothesis used at every iteration of that search.
-/

namespace KSum.Facility
open KSum.Balanced

variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {es : List E} {c : E → ℚ} {φ : V → ℚ} {vs js ws : List V}
    {k h : ℕ} {z : List E × List V} {F : Finset E} {O : Finset V}

omit [DecidableEq V] [DecidableEq E] in
theorem cost_cast (c : E → ℚ) (φ : V → ℚ) (B : Finset E) (U : Finset V) :
    (physicalCost c φ B U : ℝ) =
      Physical.bill (fun e => (c e : ℝ)) B + ∑ f ∈ U, (φ f : ℝ) := by
  simp only [physicalCost, Physical.bill, Rat.cast_add, Rat.cast_sum]

theorem PhysicalOpt.lower (ho : PhysicalOpt G js.toFinset ws.toFinset c φ k F O)
    (B : Finset E) (U : Finset V) (hu : Served G js.toFinset ws.toFinset k B U) :
    Physical.bill (fun e => (c e : ℝ)) F + (∑ f ∈ O, (φ f : ℝ)) ≤
      (physicalCost c φ B U : ℝ) := by
  rw [← cost_cast]
  exact Rat.cast_le.mpr (ho.2 B U hu)

omit [DecidableEq E] in
theorem feesOn_sum (φ : V → ℚ) (hs : O ⊆ ws.toFinset) :
    (∑ f ∈ O, (feesOn ws φ f : ℝ)) = ∑ f ∈ O, (φ f : ℝ) := by
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [feesOn, ite_eq_left (List.mem_toFinset.mp (hs hf))]

omit [DecidableEq E] in
theorem cost_on_sites (c : E → ℚ) (φ : V → ℚ) (B : Finset E) (hs : O ⊆ ws.toFinset) :
    physicalCost c (feesOn ws φ) B O = physicalCost c φ B O := by
  unfold physicalCost
  congr 1
  refine Finset.sum_congr rfl fun f hf => ?_
  exact ite_eq_left (List.mem_toFinset.mp (hs hf))

theorem PhysicalOpt.on_sites (ho : PhysicalOpt G js.toFinset ws.toFinset c φ k F O) :
    PhysicalOpt G js.toFinset ws.toFinset c (feesOn ws φ) k F O := by
  refine ⟨ho.1, fun B U hu => ?_⟩
  rw [cost_on_sites _ _ _ ho.1.1, cost_on_sites _ _ _ hu.1]
  exact ho.2 B U hu

/-- For the count determined by the retained sites of this very optimum,
the seed and the bounded-height comparison are available together.
The program receives neither the count nor a comparison certificate. -/
theorem trial_upper {ε : ℝ} (hc : ∀ e, 0 ≤ c e) (hf : ∀ f, 0 ≤ φ f)
    (he : ∀ e, e ∈ es) (hv : ∀ v, v ∈ vs) (hh : 0 < h) (hε : 8 ≤ (h : ℝ) * ε)
    (ho : PhysicalOpt G js.toFinset ws.toFinset c φ k F O)
    (hj : js.toFinset.Nonempty) (hz : solveAt G es c φ vs js ws k h = some z) :
    (outcomeCost c φ z : ℝ) ≤
      (Real.log 4 + ε) * Physical.bill (fun e => (c e : ℝ)) F + ∑ f ∈ O, (φ f : ℝ) := by
  let _ : Fintype E := ⟨es.toFinset, fun e => List.mem_toFinset.mpr (he e)⟩
  obtain ⟨R, K, u, ⟨l, hl, init⟩, higher⟩ := seed_comparison hc hf he ho.1
  obtain ⟨S, hs, hb⟩ := higher h hh
  obtain ⟨Y, P, comp⟩ := packed hc hf he hv ho.1 u hs hb l
  obtain ⟨_, _, good, tree, colorEq, _⟩ := seed_spec hc hl
  let blocks := menu G es c vs js ws h
  let m := searchData es js c φ (2^h) l blocks
  have seedGood : ∀ i ∈ l, Good G js.toFinset ws.toFinset i :=
    fun i hi => good i (List.mem_toFinset.mpr hi)
  have menuGood : ∀ b ∈ blocks, ∀ i ∈ b, Good G js.toFinset ws.toFinset i :=
    fun _ hB => menu_good hB
  have hx : Search.ExchangeTheorem (Search.copies m js.toFinset.card) none :=
    fun _ _ _ inst => F2 inst
  have start : Search.energy m l.toFinset ≤
      2 * Physical.bill (fun e => (c e : ℝ)) F + ∑ f ∈ O, (φ f : ℝ) :=
    (data_energy es js c φ (2^h) l blocks he _).le.trans init
  have pos : 0 ≤ Physical.bill (fun e => (c e : ℝ)) F :=
    Finset.sum_nonneg fun e _ => Rat.cast_nonneg.mpr (hc e)
  obtain ⟨countJ, countO, _⟩ := u.sites
  have budget := countO.trans ho.1.2.1
  have hq : R.card ≤ countLimit js ws k :=
    le_min budget (le_min countJ (countO.trans (Finset.card_le_card ho.1.1)))
  obtain ⟨_, bound⟩ := Search.runCopied_guarantee m hx
    (data_valid es c φ (2^h) blocks tree colorEq) (Finset.mem_insert_self ..)
    (reds_at_root _ _) (fun e _ => hc e) comp hh (Finset.card_pos.mpr hj) pos hε start
    (fun _ had => admitted_lower he hf seedGood menuGood budget ho.lower had)
  exact (Rat.cast_le.mpr (solveAt_min hj hz hq hl)).trans
    ((decode_bill es js c φ (2^h) l blocks he hf _).trans bound)

theorem zero_upper {ε : ℝ} (hc : ∀ e, 0 ≤ c e) (hf : ∀ f, 0 ≤ φ f)
    (he : 0 ≤ ε) (hj : js.toFinset = ∅) (hz : solveAt G es c φ vs js ws k h = some z)
    (F : Finset E) (O : Finset V) :
    (outcomeCost c φ z : ℝ) ≤
      (Real.log 4 + ε) * Physical.bill (fun e => (c e : ℝ)) F + ∑ f ∈ O, (φ f : ℝ) := by
  rw [solveAt, ite_eq_left hj] at hz
  obtain rfl := Option.some.inj hz
  have pos : 0 ≤ Physical.bill (fun e => (c e : ℝ)) F :=
    Finset.sum_nonneg fun e _ => Rat.cast_nonneg.mpr (hc e)
  have fees : 0 ≤ ∑ f ∈ O, (φ f : ℝ) := Finset.sum_nonneg fun f _ => Rat.cast_nonneg.mpr (hf f)
  simpa [outcomeCost, physicalCost] using
    add_nonneg (mul_nonneg (add_nonneg log_four_bounds.1 he) pos) fees

end KSum.Facility

/-!
# F1: feasibility and the total-price bound on physical outputs

This file concerns the function computed, including rejection and
the cost guarantee. It does not assert a machine-time bound.
-/

namespace KSum.Facility

variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {es : List E} {c : E → ℚ} {φ : V → ℚ} {vs js ws : List V}
    {k a b : ℕ} {z : List E × List V} {F : Finset E} {O : Finset V}

/-- Every feasible input yields a pair of actual lists. There are no
assumptions on the site count chosen by the algorithm. -/
theorem solve_of_served (hc : ∀ e, 0 ≤ c e) (hf : ∀ f ∈ ws.toFinset, 0 ≤ φ f)
    (he : ∀ e, e ∈ es) (sv : Served G js.toFinset ws.toFinset k F O) (vs : List V) (a b : ℕ) :
    ∃ y, solve G es c φ vs js ws k a b = some y ∧ y.1.Nodup ∧ y.2.Nodup ∧
      Served G js.toFinset ws.toFinset k y.1.toFinset y.2.toFinset := by
  cases hz : solve G es c φ vs js ws k a b with
  | none => exact ((solve_none_iff hc hf he).mp hz ⟨F, O, sv⟩).elim
  | some y => exact ⟨y, rfl, solve_some hc he hz⟩

/-- The same arbitrary optimum supplies both terms on the right. Only
the connection component of that optimum is multiplied by the ratio. -/
theorem solve_upper (hc : ∀ e, 0 ≤ c e) (hf : ∀ f ∈ ws.toFinset, 0 ≤ φ f)
    (he : ∀ e, e ∈ es) (hv : ∀ v, v ∈ vs) (ha : 0 < a) (hab : a ≤ b)
    (hz : solve G es c φ vs js ws k a b = some z)
    (ho : PhysicalOpt G js.toFinset ws.toFinset c φ k F O) :
    (physicalCost c φ z.1.toFinset z.2.toFinset : ℝ) ≤
      (Real.log 4 + (a : ℝ)/b) * (∑ e ∈ F, (c e : ℝ)) + ∑ f ∈ O, (φ f : ℝ) := by
  have sv := (solve_some hc he hz).2.2
  rw [← cost_on_sites c φ z.1.toFinset sv.1, ← feesOn_sum φ ho.1.1]
  unfold solve at hz
  rcases Finset.eq_empty_or_nonempty js.toFinset with hj | hj
  · exact zero_upper hc (feesOn_nonneg hf) (show 0 ≤ (a : ℝ)/b by positivity) hj hz F O
  · obtain ⟨hh, big, _⟩ := horizon_bounds ha hab
    rw [mul_comm] at big
    exact trial_upper hc (feesOn_nonneg hf) he hv (by omega) big ho.on_sites hj hz

/-- F1, excluding the running-time claim. The graph and vertex tables
are explicit, with no assumption of connectivity, disjointness of clients
and sites, strict positive costs, input-list uniqueness or positive k.
Fees need be nonnegative only at candidate sites. -/
theorem F1 (G : Network V E) (es : List E) (c : E → ℚ) (φ : V → ℚ)
    (vs js ws : List V) (k a b : ℕ)
    (hc : ∀ e, 0 ≤ c e) (hf : ∀ f ∈ ws.toFinset, 0 ≤ φ f)
    (he : ∀ e, e ∈ es) (hv : ∀ v, v ∈ vs) (ha : 0 < a) (hab : a ≤ b) :
    (solve G es c φ vs js ws k a b = none ↔
      ¬ ∃ B U, Served G js.toFinset ws.toFinset k B U) ∧
    ∀ z, solve G es c φ vs js ws k a b = some z →
      z.1.Nodup ∧ z.2.Nodup ∧ Served G js.toFinset ws.toFinset k z.1.toFinset z.2.toFinset ∧
      (∃ F O, PhysicalOpt G js.toFinset ws.toFinset c φ k F O) ∧
      ∀ F O, PhysicalOpt G js.toFinset ws.toFinset c φ k F O →
        (physicalCost c φ z.1.toFinset z.2.toFinset : ℝ) ≤
          (Real.log 4 + (a : ℝ)/b) * (∑ e ∈ F, (c e : ℝ)) + ∑ f ∈ O, (φ f : ℝ) := by
  refine ⟨solve_none_iff hc hf he, fun z hz => ?_⟩
  obtain ⟨ndE, ndV, sv⟩ := solve_some hc he hz
  exact ⟨ndE, ndV, sv, optimum_exists c φ he ⟨_, _, sv⟩,
    fun _ _ opt => solve_upper hc hf he hv ha hab hz opt⟩

end KSum.Facility
