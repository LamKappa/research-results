import Steiner.GroupedSearch

namespace KSum.Facility
open KSum.Balanced Physical
variable {V E : Type}

structure Atom (V E : Type) where
  ends : Option V × Option V
  site : V
  route : List E
deriving DecidableEq

def graph (V E : Type) : Network (Option V) (Atom V E) := ⟨Atom.ends⟩
def color (i : Atom V E) : Bool := i.ends.1.isNone || i.ends.2.isNone
def opening (φ : V → ℚ) (i : Atom V E) := if color i then φ i.site else 0
def support [DecidableEq E] (i : Atom V E) := i.route.toFinset

variable [DecidableEq V] [DecidableEq E]

def charge (c : E → ℚ) (φ : V → ℚ) (i : Atom V E) :=
  (∑ e ∈ support i, c e) + opening φ i

def clients (J : Finset V) : Finset (Option V) := J.image some
def ground (J : Finset V) : Finset (Option V) := insert none (clients J)
def reds (F : Finset (Atom V E)) := F.filter (fun i => color i = true)

def Good (G : Network V E) (J W : Finset V) (i : Atom V E) : Prop :=
  i.ends.1 ∈ ground J ∧ i.ends.2 ∈ ground J ∧
  (color i = true → i.site ∈ W) ∧
  Physical.Reach G (support i) (i.ends.1.getD i.site) (i.ends.2.getD i.site)

def Served (G : Network V E) (J W : Finset V) (k : ℕ)
    (F : Finset E) (O : Finset V) : Prop :=
  O ⊆ W ∧ O.card ≤ k ∧ ∀ j ∈ J, ∃ f ∈ O, Physical.Reach G F f j

def physicalCost (c : E → ℚ) (φ : V → ℚ) (F : Finset E) (O : Finset V) :=
  (∑ e ∈ F, c e) + ∑ f ∈ O, φ f

noncomputable def energy [Fintype E] (c : E → ℚ) (φ : V → ℚ) (A : Finset (Atom V E)) :=
  Ledger.energy Finset.univ (fun e => (c e : ℝ)) support (fun i => (opening φ i : ℝ)) A

/-- One comparison block, with an optional attachment to the virtual root. -/
structure Offers [Fintype E] (G : Network V E) (J W : Finset V) (c : E → ℚ) (φ : V → ℚ)
    (menu : List (List (Atom V E))) (K : Finset V) (f : Option V)
    (price : ℝ) (B : Finset (Atom V E)) : Prop where
  menuItem : ∃ l ∈ menu, l.toFinset = B
  ok : ∀ i ∈ B, Good G J W i
  connected : spans (graph V E) B (if f.isSome then ground K else clients K)
  inside : nodes (graph V E) B ⊆ (if f.isSome then ground K else clients K)
  count : B.card ≤ K.card - (if f.isSome then 0 else 1)
  redCount : (reds B).card = if f.isSome then 1 else 0
  bound : energy c φ B ≤ Real.log 4 * price + (f.map (fun v => (φ v : ℝ))).getD 0

end KSum.Facility

/-!
# Customer-only band cuts for facility trees

The original site-to-root route is separate from the customer labels.
Cuts may place a singleton below a boundary. Such a piece contributes no
blue edge, has zero price, and can only witness a reflexive connection.
Filter these pieces out, keeping the top tree even if it is a singleton.
For initialization use the original representative as a new singleton
top and keep every two-leaf piece as an ordinary piece.
-/

namespace KSum.FacilityDecomp
open BTree Physical Normalize

variable {V E : Type}

/-- A blue edge is created at each fork of a client tree. -/
def blue (t : BTree V) : ℕ := t.labels.length - 1

theorem labels_pos (t : BTree V) : 0 < t.labels.length :=
  List.length_pos_of_mem t.rep_mem

/-- The number of blue witnesses is exact for every offset, before
discarding singleton pieces. -/
theorem pieces_blue (h : ℕ) (t : BTree V) (d : ℕ) :
    ((pieces h t d).map blue).sum = t.labels.length - 1 := by
  induction t generalizing d with
  | tip => simp [pieces, bands, blue]
  | fork v l a r b hl hr =>
    have hL := labels_pos l
    have hR := labels_pos r
    cases d with
    | zero =>
      have il := hl (h - 1)
      have ir := hr (h - 1)
      simp only [pieces, List.map_cons, List.sum_cons] at il ir
      simp only [pieces, bands, List.map_cons, List.map_append, List.sum_cons,
        List.sum_append, blue, labels, List.length_append, List.length_cons,
        List.length_nil] at il ir ⊢
      omega
    | succ d =>
      have il := hl d
      have ir := hr d
      have pl := labels_pos (bands h l d).1
      have pr := labels_pos (bands h r d).1
      simp only [pieces, List.map_cons, List.sum_cons] at il ir
      simp only [pieces, bands, List.map_cons, List.map_append, List.sum_cons,
        List.sum_append, blue, labels, List.length_append] at il ir ⊢
      omega

/-- Truncation does not duplicate a label *within* any one piece. -/
theorem pieces_nodup (h : ℕ) (t : BTree V) (d : ℕ) (hn : t.labels.Nodup) :
    ∀ p ∈ pieces h t d, p.labels.Nodup := by
  induction t generalizing d with
  | tip v =>
    intro p hp
    simp [pieces, bands] at hp
    exact hp.symm ▸ hn
  | fork v l a r b hl hr =>
    obtain ⟨nl, nr, sep⟩ := List.nodup_append.mp hn
    intro p hp
    cases d with
    | zero =>
      simp only [pieces, bands, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | rfl | hpl | rfl | hpr
      · have hne := sep _ l.rep_mem _ r.rep_mem
        simp [labels, hne]
      · exact hl _ nl _ List.mem_cons_self
      · exact hl _ nl p (List.mem_cons.mpr (Or.inr hpl))
      · exact hr _ nr _ List.mem_cons_self
      · exact hr _ nr p (List.mem_cons.mpr (Or.inr hpr))
    | succ d =>
      simp only [pieces, bands, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | hpl | hpr
      · exact List.nodup_append.mpr ⟨hl d nl _ List.mem_cons_self,
          hr d nr _ List.mem_cons_self, fun x hx y hy =>
          sep x (l.piece_labels_subset h d List.mem_cons_self x hx)
            y (r.piece_labels_subset h d List.mem_cons_self y hy)⟩
      · exact hl d nl p (List.mem_cons.mpr (Or.inr hpl))
      · exact hr d nr p (List.mem_cons.mpr (Or.inr hpr))

/-- Every retained ordinary tree has at least two distinct labels when
the original labels are distinct. -/
def ordinary (ps : List (BTree V)) : List (BTree V) :=
  ps.filter (fun t => decide (2 ≤ t.labels.length))

theorem mem_ordinary {p : BTree V} {ps : List (BTree V)} :
    p ∈ ordinary ps ↔ p ∈ ps ∧ 2 ≤ p.labels.length := by
  simp [ordinary]

private theorem singleton_tip {t : BTree V} (ht : ¬ 2 ≤ t.labels.length) :
    ∃ v, t = .tip v := by
  cases t with
  | tip v => exact ⟨v, rfl⟩
  | fork v l a r b =>
    simp only [labels, List.length_append] at ht
    have := labels_pos l
    have := labels_pos r
    omega

theorem ordinary_sum {M : Type} [AddMonoid M] (g : BTree V → M)
    (hg : ∀ v, g (.tip v) = 0) (ps : List (BTree V)) :
    ((ordinary ps).map g).sum = (ps.map g).sum := by
  induction ps with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : 2 ≤ t.labels.length
    · have eq : ordinary (t :: ts) = t :: ordinary ts := by simp [ordinary, h]
      rw [eq, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
    · have eq : ordinary (t :: ts) = ordinary ts := by simp [ordinary, h]
      obtain ⟨v, rfl⟩ := singleton_tip h
      rw [eq, ih, List.map_cons, List.sum_cons, hg, zero_add]

/-- Singleton pieces can only link a vertex to itself. -/
theorem retain_links {ps qs : List (BTree V)}
    (keep : ∀ p ∈ ps, 2 ≤ p.labels.length → p ∈ qs)
    {x y : V} (h : Linked ps x y) : Linked qs x y := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih =>
    obtain ⟨p, hp, hx, hy⟩ := hxy
    by_cases hlarge : 2 ≤ p.labels.length
    · exact ih.tail ⟨p, keep p hp hlarge, hx, hy⟩
    · obtain ⟨v, rfl⟩ := singleton_tip hlarge
      rw [List.mem_singleton.mp hy, ← List.mem_singleton.mp hx]
      exact ih

/-- The extra length when the stem continues all the way to the
representative fits into the factor two at height one. -/
theorem pieces_one_cost (t : BTree V) (ht : t.Nonneg) :
    ((pieces 1 t 0).map cost).sum + t.near ≤ 2 * t.cost := by
  have he : extra 1 t 0 = t.nearMass - t.near := by
    simpa using t.extra_sum 0
  rw [pieces_cost, he]
  linarith [t.mass_add_far_le_cost, (t.near_nonneg ht).trans t.near_le_far]

end KSum.FacilityDecomp

/-!
# One site, one distinguished customer piece, and ordinary pieces

A segment is priced with a single stem. Its head will receive a site leaf
later, at the witness stage. In particular the site is not a new customer.
-/

namespace KSum.FacilityDecomp
open BTree Physical Normalize

variable {V E : Type} [DecidableEq E]

/-- The customer subtree before cutting, including a separate site access. -/
structure Normal (G : Network V E) (c : E → ℝ) (f : V) (K : Finset V)
    (t : BTree V) (s : ℝ) : Prop where
  nonneg : t.Nonneg
  stem : 0 ≤ s
  access : Route G c f t.root s
  routed : t.Routed (Route G c)
  distinct : t.labels.Nodup
  labels : ∀ x, x ∈ t.labels ↔ x ∈ K

structure Segment (V : Type) where
  stem : ℝ
  head : BTree V
  tail : List (BTree V)

def Segment.trees (s : Segment V) := s.head :: s.tail

def Segment.count (s : Segment V) := (s.trees.map blue).sum

noncomputable def Segment.price (s : Segment V) := s.stem + (s.trees.map cost).sum

/-- This predicate concerns the customer part of a piece only. -/
structure Small (G : Network V E) (c : E → ℝ) (h : ℕ) (K : Finset V) (p : BTree V) :
    Prop where
  routed : p.Routed (Route G c)
  distinct : p.labels.Nodup
  height : p.height ≤ h
  inside : ∀ x ∈ p.labels, x ∈ K

/-- Each tree with a site has one head and a list of ordinary pieces. -/
structure Segment.Valid (s : Segment V) (G : Network V E) (c : E → ℝ)
    (h : ℕ) (f : V) (K : Finset V) : Prop where
  access : Route G c f s.head.root s.stem
  each : ∀ p ∈ s.trees, Small G c h K p
  ordinary : ∀ p ∈ s.tail, 2 ≤ p.labels.length
  linked : ∀ x ∈ K, Linked s.trees x s.head.rep
  count : s.count + 1 = K.card

variable {G : Network V E} {c : E → ℝ} {h d : ℕ} {f : V} {K : Finset V}
    {t : BTree V} {a : ℝ} {s : Segment V}

theorem route_nonneg (hp : ∀ e, 0 ≤ c e) {x y : V} (hr : Route G c x y a) : 0 ≤ a := by
  obtain ⟨B, _, hb⟩ := hr
  exact le_trans (Finset.sum_nonneg fun e _ => hp e) hb

theorem routed_nonneg (hp : ∀ e, 0 ≤ c e) (hr : t.Routed (Route G c)) : t.Nonneg := by
  induction t with
  | tip => trivial
  | fork v l x r y il ir =>
    exact ⟨il hr.1, route_nonneg hp hr.2.1, ir hr.2.2.1, route_nonneg hp hr.2.2.2⟩

theorem Small.arity (p : Small G c h K t) :
    1 ≤ t.labels.length ∧ t.labels.length ≤ 2 ^ h :=
  ⟨labels_pos t, t.labels_len_le.trans (Nat.pow_le_pow_right (by decide) p.height)⟩

theorem Normal.size [DecidableEq V] (n : Normal G c f K t a) :
    t.labels.length = K.card := by
  have he : t.labels.toFinset = K := by
    ext x
    exact List.mem_toFinset.trans (n.labels x)
  rw [← he, List.toFinset_card_of_nodup n.distinct]

theorem Segment.Valid.cover (v : s.Valid G c h f K) (x : V) :
    x ∈ s.trees.flatMap labels ↔ x ∈ K := by
  constructor
  · intro hx
    obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.mp hx
    exact (v.each p hp).inside x hxp
  · intro hx
    apply List.mem_flatMap.mpr
    rcases (v.linked x hx).cases_head with he | ⟨_, ⟨p, hp, hxp, _⟩, _⟩
    · exact ⟨s.head, List.mem_cons_self, he.symm ▸ s.head.rep_mem⟩
    · exact ⟨p, hp, hxp⟩

theorem Segment.Valid.connected (v : s.Valid G c h f K) {x y : V}
    (hx : x ∈ K) (hy : y ∈ K) : Linked s.trees x y := by
  have rev {u w : V} (hl : Linked s.trees u w) : Linked s.trees w u := by
    induction hl with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨p, hp, hu, hw⟩ := step
      exact (Relation.ReflTransGen.single ⟨p, hp, hw, hu⟩).trans ih
  exact (v.linked x hx).trans (rev (v.linked y hy))

noncomputable def cut (h : ℕ) (t : BTree V) (d : ℕ) (a : ℝ) : Segment V :=
  ⟨a, (bands h t d).1, ordinary (bands h t d).2⟩

noncomputable def initial (t : BTree V) (a : ℝ) : Segment V :=
  ⟨a + t.near, .tip t.rep, ordinary (pieces 1 t 0)⟩

theorem cut_root (h : ℕ) (t : BTree V) (d : ℕ) (a : ℝ) :
    (cut h t d a).head.root = t.root := t.band_root h d

theorem cut_price (h : ℕ) (t : BTree V) (d : ℕ) (a : ℝ) :
    (cut h t d a).price = a + ((pieces h t d).map cost).sum := by
  simp only [Segment.price, Segment.trees, cut, pieces, List.map_cons, List.sum_cons,
    ordinary_sum cost (fun _ => rfl)]

theorem initial_price (t : BTree V) (a : ℝ) :
    (initial t a).price = a + t.near + ((pieces 1 t 0).map cost).sum := by
  simp only [Segment.price, Segment.trees, initial, List.map_cons, List.sum_cons,
    ordinary_sum cost (fun _ => rfl), cost, zero_add]

theorem cut_blue (h : ℕ) (t : BTree V) (d : ℕ) (a : ℝ) :
    (cut h t d a).count = t.labels.length - 1 := by
  rw [← pieces_blue h t d]
  simp only [Segment.count, Segment.trees, cut, pieces, List.map_cons, List.sum_cons,
    ordinary_sum blue (fun _ => rfl)]

theorem initial_blue (t : BTree V) (a : ℝ) :
    (initial t a).count = t.labels.length - 1 := by
  rw [← pieces_blue 1 t 0]
  simp only [Segment.count, Segment.trees, initial, List.map_cons, List.sum_cons,
    ordinary_sum blue (fun _ => rfl)]
  exact Nat.zero_add _

private theorem certify [DecidableEq V] (hp : ∀ e, 0 ≤ c e) (n : Normal G c f K t a)
    (hd : d < h) (access : Route G c f s.head.root s.stem) (hr : t.rep ∈ s.head.labels)
    (raw : ∀ p ∈ s.trees, p ∈ pieces h t d ∨ p = .tip t.rep)
    (keep : ∀ p ∈ pieces h t d, 2 ≤ p.labels.length → p ∈ s.trees)
    (ord : ∀ p ∈ s.tail, 2 ≤ p.labels.length) (hc : s.count = t.labels.length - 1) :
    s.Valid G c h f K := by
  refine ⟨access, ?_, ord, ?_, ?_⟩
  · intro p hp'
    rcases raw p hp' with hpiece | rfl
    · exact ⟨t.pieces_routed (Route G c) (route_zero G c) (route_add G c hp)
        h d n.routed p hpiece, pieces_nodup h t d n.distinct p hpiece,
        t.pieces_height hd p hpiece, fun x hx =>
          (n.labels x).mp (t.piece_labels_subset h d hpiece x hx)⟩
    · refine ⟨trivial, by simp [labels], Nat.zero_le _, fun x hx => ?_⟩
      rw [List.mem_singleton.mp hx]
      exact (n.labels _).mp t.rep_mem
  · intro x hx
    exact (retain_links keep (t.linked_rep h d ((n.labels x).mpr hx))).tail
      ⟨s.head, List.mem_cons_self, hr, s.head.rep_mem⟩
  · rw [hc, ← n.size]
    have := labels_pos t
    omega

theorem cut_valid [DecidableEq V] (hp : ∀ e, 0 ≤ c e) (n : Normal G c f K t a)
    (hd : d < h) : (cut h t d a).Valid G c h f K := by
  refine certify hp n hd ?_ (t.rep_in_head h d) ?_ ?_ ?_ (cut_blue h t d a)
  · rw [cut_root]
    exact n.access
  · intro p hmem
    left
    rcases List.mem_cons.mp hmem with he | hl
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons.mpr (Or.inr (mem_ordinary.mp hl).1)
  · intro p hmem h2
    rcases List.mem_cons.mp hmem with he | hl
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons.mpr (Or.inr (mem_ordinary.mpr ⟨hl, h2⟩))
  · exact fun _ hmem => (mem_ordinary.mp hmem).2

theorem initial_valid [DecidableEq V] (hp : ∀ e, 0 ≤ c e) (n : Normal G c f K t a) :
    (initial t a).Valid G c 1 f K := by
  refine certify hp n (Nat.zero_lt_one) ?_ (List.mem_singleton_self _) ?_ ?_ ?_
    (initial_blue t a)
  · exact route_add G c hp n.access
      (t.near_routed (Route G c) (route_zero G c) (route_add G c hp) n.routed)
  · intro p hmem
    rcases List.mem_cons.mp hmem with he | hl
    · exact Or.inr he
    · exact Or.inl (mem_ordinary.mp hl).1
  · exact fun _ hmem h2 => List.mem_cons.mpr (Or.inr (mem_ordinary.mpr ⟨hmem, h2⟩))
  · exact fun _ hmem => (mem_ordinary.mp hmem).2

/-- Every ordinary initial piece consists of exactly two customer leaves. -/
theorem initial_pairs (t : BTree V) (a : ℝ) {p : BTree V} (hp : p ∈ (initial t a).tail) :
    p.labels.length = 2 := by
  obtain ⟨hm, h2⟩ := mem_ordinary.mp hp
  exact le_antisymm (p.labels_len_le.trans (Nat.pow_le_pow_right (by decide)
    (t.pieces_height Nat.zero_lt_one p hm))) h2

theorem initial_le (n : Normal G c f K t a) :
    (initial t a).price ≤ 2 * (a + t.cost) := by
  rw [initial_price]
  linarith [pieces_one_cost t n.nonneg, n.stem]

theorem cheap_cut (n : Normal G c f K t a) (hh : 0 < h) :
    ∃ d < h, (cut h t d a).price ≤ (1 + 1 / (h : ℝ)) * (a + t.cost) := by
  cases h with
  | zero => omega
  | succ q =>
    obtain ⟨d, hd, hcost, _⟩ := t.cheap_bounded_pieces n.nonneg q
    refine ⟨d, hd, ?_⟩
    rw [cut_price]
    have he : 0 ≤ 1 / ((q + 1 : ℕ) : ℝ) * a :=
      mul_nonneg (by positivity) n.stem
    linarith

end KSum.FacilityDecomp

/-!
# From a physical service solution to both comparison families

We first select exactly one already-open site in each client-containing
component. A spanning subforest and the disjoint edge sets of its selected
components pay for the normalized trees. The same selection and customer
partition are used for the two-edge-label initialization and for every
positive comparison height. All statements are existential bounds on a
comparison solution, with no claim that the selected solution is known to
the algorithm.
-/

namespace KSum.FacilityDecomp
open Physical Normalize BTree

variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {c : E → ℝ} {F : Finset E}
    {J O R : Finset V} {K : V → Finset V} {t : V → BTree V} {a : V → ℝ}

omit [DecidableEq V] in
private theorem backwards {x y : V} (hr : Reach G F x y) : Reach G F y x := by
  induction hr with
  | refl => exact .refl
  | tail _ hs ih => exact Network.compose G (.tail .refl (G.adj_symm hs)) ih

/-- Every retained site serves the whole customer set of its original
component. No site is retained in a customer-free component. -/
structure Assignment (G : Network V E) (F : Finset E) (J O R : Finset V)
    (K : V → Finset V) : Prop where
  subset : R ⊆ O
  separate : ∀ f ∈ R, ∀ g ∈ R, Reach G F f g → f = g
  clients : ∀ f ∈ R, ∀ j, j ∈ K f ↔ j ∈ J ∧ Reach G F f j
  nonempty : ∀ f ∈ R, (K f).Nonempty
  disjoint : (R : Set V).PairwiseDisjoint K
  cover : R.biUnion K = J

theorem assignment (serve : ∀ j ∈ J, ∃ f ∈ O, Reach G F f j) :
    ∃ R K, Assignment G F J O R K := by
  classical
  let U := O.filter (fun f => ∃ j ∈ J, Reach G F f j)
  let B (f : V) := J.filter (fun j => Reach G F f j)
  obtain ⟨R, hR⟩ := representatives_exist G F U
  refine ⟨R, B, fun _ hf => (Finset.mem_filter.mp (hR.subset hf)).1,
    hR.separate, fun _ _ _ => Finset.mem_filter, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨j, hj, hr⟩ := (Finset.mem_filter.mp (hR.subset hf)).2
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hr⟩⟩
  · intro f hf g hg hfg
    apply Finset.disjoint_left.mpr
    intro j jf jg
    exact hfg (hR.separate f hf g hg (Network.compose G (Finset.mem_filter.mp jf).2
      (backwards (Finset.mem_filter.mp jg).2)))
  · ext j
    constructor
    · intro hj
      obtain ⟨_, _, hj'⟩ := Finset.mem_biUnion.mp hj
      exact (Finset.mem_filter.mp hj').1
    · intro hj
      obtain ⟨f, hf, hr⟩ := serve j hj
      obtain ⟨g, hg, hfg⟩ := hR.covers f (Finset.mem_filter.mpr ⟨hf, j, hj, hr⟩)
      exact Finset.mem_biUnion.mpr ⟨g, hg,
        Finset.mem_filter.mpr ⟨hj, Network.compose G (backwards hfg) hr⟩⟩

theorem Assignment.unique (u : Assignment G F J O R K) (j : V) (hj : j ∈ J) :
    ∃! f, f ∈ R ∧ Reach G F f j := by
  rw [← u.cover] at hj
  obtain ⟨f, hf, hjf⟩ := Finset.mem_biUnion.mp hj
  have hr := ((u.clients f hf j).mp hjf).2
  exact ⟨f, ⟨hf, hr⟩, fun g h => u.separate g h.1 f hf
    (Network.compose G h.2 (backwards hr))⟩

theorem Assignment.total (u : Assignment G F J O R K) :
    (∑ f ∈ R, (K f).card) = J.card :=
  (Finset.card_biUnion u.disjoint).symm.trans (congrArg Finset.card u.cover)

theorem Assignment.sites (u : Assignment G F J O R K) :
    R.card ≤ J.card ∧ R.card ≤ O.card ∧ (J.Nonempty → 0 < R.card) := by
  refine ⟨?_, Finset.card_le_card u.subset, ?_⟩
  · calc
      R.card = ∑ _f ∈ R, (1 : ℕ) := by simp
      _ ≤ ∑ f ∈ R, (K f).card := Finset.sum_le_sum fun f hf => (u.nonempty f hf).card_pos
      _ = J.card := u.total
  · rintro ⟨j, hj⟩
    obtain ⟨f, ⟨hf, _⟩, _⟩ := u.unique j hj
    exact Finset.card_pos.mpr ⟨f, hf⟩

theorem Assignment.fees (u : Assignment G F J O R K) (fee : V → ℝ)
    (hfee : ∀ f ∈ O, 0 ≤ fee f) :
    (∑ f ∈ R, fee f) ≤ ∑ f ∈ O, fee f :=
  Finset.sum_le_sum_of_subset_of_nonneg u.subset (fun f hf _ => hfee f hf)

/-- Selected component edge sets are disjoint, including after pruning
cycles to a spanning subforest. -/
private theorem sides (u : Assignment G F J O R K) {A : Finset E} (ha : A ⊆ F) :
    (R : Set V).PairwiseDisjoint (side G A) := by
  classical
  intro f hf g hg hfg
  apply Finset.disjoint_left.mpr
  intro e ef eg
  have h₁ : Reach G A f (G.ends e).1 := (Finset.mem_filter.mp ef).2
  have h₂ : Reach G A g (G.ends e).1 := (Finset.mem_filter.mp eg).2
  exact hfg (u.separate f hf g hg
    (reach_mono G ha (Network.compose G h₁ (backwards h₂))))

private theorem side_bill (u : Assignment G F J O R K) {A : Finset E} (ha : A ⊆ F)
    (hp : ∀ e, 0 ≤ c e) :
    (∑ f ∈ R, bill c (side G A f)) ≤ bill c F := by
  have hi : R.biUnion (side G A) ⊆ F := by
    intro e he
    obtain ⟨f, _, hf⟩ := Finset.mem_biUnion.mp he
    exact ha (side_subset G A f hf)
  unfold bill
  rw [← Finset.sum_biUnion (sides u ha)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hi (fun e _ _ => hp e)

/-- Any physical service solution has a separate normalized customer
tree and a stem for each retained site. The roots always remain physical
vertices, and sites do not enter the label list merely because they open. -/
theorem Assignment.normalize (u : Assignment G F J O R K) (hp : ∀ e, 0 ≤ c e) :
    ∃ (t : V → BTree V) (a : V → ℝ),
      (∀ f ∈ R, Normal G c f (K f) (t f) (a f)) ∧
      (∑ f ∈ R, (a f + (t f).cost)) ≤ bill c F := by
  classical
  obtain ⟨A, ha, hf, hreach⟩ := forest_spanning G F
  have one (f : V) (hr : f ∈ R) :
      ∃ (q : BTree V) (b : ℝ), Normal G c f (K f) q b ∧
        b + q.cost ≤ bill c (side G A f) := by
    obtain ⟨j, hj⟩ := u.nonempty f hr
    obtain ⟨hj', hfj⟩ := (u.clients f hr j).mp hj
    have hsite : Reach G (side G A f) f j :=
      (reach_side_iff G).mpr ((hreach f j).mpr hfj)
    obtain ⟨q, b, hn, hb, path, routed, hcost, nd, labels⟩ :=
      rooted_normalization G c hp J (side G A f) f (hf.mono G (side_subset G A f))
        ⟨j, hj', hsite⟩
    refine ⟨q, b, ⟨hn, hb, path, routed, nd, fun x => ?_⟩, hcost⟩
    rw [labels, reach_side_iff, hreach, u.clients f hr]
  let q (f : V) := if hr : f ∈ R then Classical.choose (one f hr) else .tip f
  let b (f : V) := if hr : f ∈ R then
      Classical.choose (Classical.choose_spec (one f hr)) else 0
  have good (f : V) (hr : f ∈ R) :
      Normal G c f (K f) (q f) (b f) ∧ b f + (q f).cost ≤ bill c (side G A f) := by
    simpa only [q, b, dite_eq_left hr] using
      Classical.choose_spec (Classical.choose_spec (one f hr))
  exact ⟨q, b, fun f hr => (good f hr).1,
    le_trans (Finset.sum_le_sum fun f hr => (good f hr).2) (side_bill u ha hp)⟩

theorem normalize (hp : ∀ e, 0 ≤ c e) (serve : ∀ j ∈ J, ∃ f ∈ O, Reach G F f j) :
    ∃ (R : Finset V) (K : V → Finset V) (t : V → BTree V) (a : V → ℝ),
      Assignment G F J O R K ∧ (∀ f ∈ R, Normal G c f (K f) (t f) (a f)) ∧
      (∑ f ∈ R, (a f + (t f).cost)) ≤ bill c F := by
  obtain ⟨S, B, u⟩ := assignment serve
  obtain ⟨q, b, hq, hc⟩ := u.normalize hp
  exact ⟨S, B, q, b, u, hq, hc⟩

/-- Cardinalities count occurrences, including one red edge per site.
No identification of repeated physical paths is made in this count. -/
theorem Assignment.counts (u : Assignment G F J O R K) {h : ℕ} {S : V → Segment V}
    (valid : ∀ f ∈ R, (S f).Valid G c h f (K f)) :
    (∑ f ∈ R, (S f).count) + R.card = J.card := by
  calc
    _ = ∑ f ∈ R, ((S f).count + 1) := by simp [Finset.sum_add_distrib]
    _ = ∑ f ∈ R, (K f).card := Finset.sum_congr rfl fun f hf => (valid f hf).count
    _ = J.card := u.total

omit [DecidableEq V] in
private theorem flip_route {x y : V} {d : ℝ} (h : Route G c x y d) :
    Route G c y x d := by
  obtain ⟨A, hp, hc⟩ := h
  exact ⟨A, backwards hp, hc⟩

omit [DecidableEq V] in
/-- A height-one ordinary piece can be used as a single customer path
of price at most the quoted tree cost, with distinct customer endpoints. -/
theorem pair_route (hp : ∀ e, 0 ≤ c e) {B : Finset V} {p : BTree V}
    (sm : Small G c 1 B p) (h2 : 2 ≤ p.labels.length) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ p.labels = [x, y] ∧ Route G c x y p.cost := by
  cases p with
  | tip => simp [labels] at h2
  | fork v l b r d =>
    have height := sm.height
    have flat {q : BTree V} (hq : q.height = 0) : ∃ x, q = .tip x := by
      cases q with
      | tip x => exact ⟨x, rfl⟩
      | fork => simp [BTree.height] at hq
    simp only [BTree.height] at height
    obtain ⟨x, rfl⟩ := flat (q := l) (by omega)
    obtain ⟨y, rfl⟩ := flat (q := r) (by omega)
    have ne : x ≠ y := by simpa [labels] using sm.distinct
    refine ⟨x, sm.inside x (by simp [labels]), y, sm.inside y (by simp [labels]),
      ne, rfl, ?_⟩
    simpa only [cost, zero_add, add_zero, root] using
      route_add G c hp (flip_route sm.routed.2.1) sm.routed.2.2.2

/-- The initial family really has a single red path and ordinary blue
paths. This is a comparison for initialization with a fixed red count. -/
def Segment.Pairs (s : Segment V) (G : Network V E) (c : E → ℝ)
    (f : V) (B : Finset V) : Prop :=
  (∃ x ∈ B, s.head = .tip x ∧ Route G c f x s.stem) ∧
  ∀ p ∈ s.tail, ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ p.labels = [x, y] ∧ Route G c x y p.cost

theorem start_pairs (hp : ∀ e, 0 ≤ c e) {f : V} {B : Finset V} {q : BTree V} {b : ℝ}
    (n : Normal G c f B q b) : (initial q b).Pairs G c f B := by
  have v := initial_valid hp n
  refine ⟨⟨q.rep, (n.labels _).mp q.rep_mem, rfl, v.access⟩, ?_⟩
  intro p hmem
  exact pair_route hp (v.each p (List.mem_cons.mpr (Or.inr hmem))) (v.ordinary p hmem)

/-- Both costs charge edges only. The same retained sites pay the
opening fees once, as quantified by Assignment.fees. -/
theorem comparison (hp : ∀ e, 0 ≤ c e) (serve : ∀ j ∈ J, ∃ f ∈ O, Reach G F f j) :
    ∃ (R : Finset V) (K : V → Finset V), Assignment G F J O R K ∧
      (∃ I : V → Segment V, (∀ f ∈ R, (I f).Valid G c 1 f (K f)) ∧
        (∀ f ∈ R, (I f).Pairs G c f (K f)) ∧
        (∑ f ∈ R, (I f).price) ≤ 2 * bill c F) ∧
      (∀ h : ℕ, 0 < h → ∃ S : V → Segment V, (∀ f ∈ R, (S f).Valid G c h f (K f)) ∧
        (∑ f ∈ R, (S f).price) ≤ (1 + 1 / (h : ℝ)) * bill c F) := by
  obtain ⟨R, K, t, a, u, n, bound⟩ := normalize hp serve
  refine ⟨R, K, u, ?_, ?_⟩
  · refine ⟨fun f => initial (t f) (a f), fun f hf => initial_valid hp (n f hf),
      fun f hf => start_pairs hp (n f hf), ?_⟩
    calc
      _ ≤ ∑ f ∈ R, 2 * (a f + (t f).cost) :=
        Finset.sum_le_sum fun f hf => initial_le (n f hf)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left bound (by norm_num)
  · intro h hh
    let α : ℝ := 1 + 1 / (h : ℝ)
    let offset (f : V) := if hf : f ∈ R then Classical.choose (cheap_cut (n f hf) hh) else 0
    let S (f : V) := cut h (t f) (offset f) (a f)
    have spec (f : V) (hf : f ∈ R) :
        offset f < h ∧ (S f).price ≤ α * (a f + (t f).cost) := by
      simpa only [S, offset, α, dite_eq_left hf] using
        Classical.choose_spec (cheap_cut (n f hf) hh)
    refine ⟨S, fun f hf => cut_valid hp (n f hf) (spec f hf).1, ?_⟩
    calc
      _ ≤ ∑ f ∈ R, α * (a f + (t f).cost) :=
        Finset.sum_le_sum fun f hf => (spec f hf).2
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left bound (by dsimp [α]; positivity)

end KSum.FacilityDecomp

/-!
# Bounded-height facility menus

In the auxiliary network a single zero-cost edge joins a private vertex
to one site. Actual edge IDs always carry the tag `some`. The auxiliary
vertex is a separate leaf even when that site is itself a customer.
Only the finite menu is computed; real-valued comparison trees occur in
proofs, never as inputs to the generator.
-/

namespace KSum.Facility
open KSum.Balanced BTree

variable {V E : Type}

namespace Menu

abbrev Link (V : Type) := Option V × Option V
abbrev Pool (V E : Type) := Anchor.Pool (Option V) (Option E)

def aux (G : Network V E) (f : V) : Network (Option V) (Option E) :=
  ⟨fun e => match e with
    | none => (some f, none)
    | some i => (some (G.ends i).1, some (G.ends i).2)⟩

def edgeList (es : List E) : List (Option E) := none :: es.map some

def weight (c : E → ℚ) : Option E → ℚ
  | none => 0
  | some i => c i

def atom (f : V) (z : Pool V E) (j : Link V) : Atom V E :=
  ⟨j, f, (z.2 j).filterMap id⟩

def unpack (f : V) (z : Pool V E) : List (Atom V E) := z.1.map (atom f z)

def leaves (js : List V) : List (Shape (Option V)) := js.map (fun j => .leaf (some j))

/-- Enumerate ordered shapes of bounded height on the explicit vertex
list. Leaves are drawn from the customer list. -/
def shapes (vs js : List V) : ℕ → List (Shape (Option V))
  | 0 => leaves js
  | h + 1 =>
    let sub := shapes vs js h
    leaves js ++ vs.flatMap (fun v =>
      sub.flatMap fun l => sub.map fun r => .join (some v) l r)

/-- An ordinary atom still has a site field, ignored by its cost and
connectivity test. A vertex from the input list fills that field. -/
def modes (vs ws : List V) : List (Bool × V) :=
  vs.map (fun f => (false, f)) ++ ws.map (fun f => (true, f))

def place (b : Bool) (f : V) (a : Shape (Option V)) : Shape (Option V) :=
  if b then .join (some f) (.leaf none) a else a

variable [DecidableEq V] [DecidableEq E]

def pools (G : Network V E) (es : List E) (c : E → ℚ) (q : Bool × V)
    (a : Shape (Option V)) : List (List (Atom V E)) :=
  (Anchor.generate (aux G q.2) (edgeList es) (weight c) (place q.1 q.2 a)).map (unpack q.2)

/-- Reachability is decided on the actual route IDs, not by a cost
oracle or a guessed reachability predicate. -/
def goodTest (G : Network V E) (js ws : List V) (i : Atom V E) : Bool :=
  let u := Kruskal.label (Kruskal.mergers G i.route)
  decide (i.ends.1 ∈ ground js.toFinset ∧ i.ends.2 ∈ ground js.toFinset ∧
    (color i = true → i.site ∈ ws.toFinset) ∧
    u (i.ends.1.getD i.site) = u (i.ends.2.getD i.site))

def accept (G : Network V E) (js ws : List V) (h : ℕ) (l : List (Atom V E)) : Bool :=
  decide (0 < l.length ∧ l.length ≤ 2 ^ h) && l.all (goodTest G js ws)

theorem test_iff (G : Network V E) (js ws : List V) (i : Atom V E) :
    goodTest G js ws i = true ↔ Good G js.toFinset ws.toFinset i := by
  simp only [goodTest, decide_eq_true_eq, Kruskal.label_eq, Good, support]

theorem accept_iff (G : Network V E) (js ws : List V) (h : ℕ) (l : List (Atom V E)) :
    accept G js ws h l = true ↔
      (0 < l.length ∧ l.length ≤ 2 ^ h) ∧ ∀ i ∈ l, Good G js.toFinset ws.toFinset i := by
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, test_iff]

end Menu

open Menu

variable [DecidableEq V] [DecidableEq E]

/-- The same list is used for all site counts and all current solutions.
Shortest routes are computed by Anchor.generate on explicit edge lists. -/
def menu (G : Network V E) (es : List E) (c : E → ℚ) (vs js ws : List V) (h : ℕ) :
    List (List (Atom V E)) :=
  let library := shapes vs js h
  ((modes vs ws).flatMap fun q => library.flatMap (pools G es c q)).filter
    (accept G js ws h)

variable {G : Network V E} {es : List E} {c : E → ℚ} {vs js ws : List V} {h : ℕ}
    {l : List (Atom V E)}

theorem menu_good (hl : l ∈ menu G es c vs js ws h) :
    ∀ i ∈ l, Good G js.toFinset ws.toFinset i :=
  ((accept_iff _ _ _ _ _).mp (List.mem_filter.mp hl).2).2

theorem menu_arity (hl : l ∈ menu G es c vs js ws h) :
    0 < l.length ∧ l.length ≤ 2 ^ h :=
  ((accept_iff _ _ _ _ _).mp (List.mem_filter.mp hl).2).1

namespace Menu

omit [DecidableEq V] [DecidableEq E] in
theorem shape_height {r : Shape (Option V)} (hr : r ∈ shapes vs js h) :
    r.height ≤ h := by
  have base {a : Shape (Option V)} (ha : a ∈ leaves js) : a.height = 0 := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    rfl
  induction h generalizing r with
  | zero => exact (base hr).le
  | succ h ih =>
    rw [shapes] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (base hr).le.trans (Nat.zero_le _)
    obtain ⟨v, _, outer⟩ := List.mem_flatMap.mp hr
    obtain ⟨l, hl, inner⟩ := List.mem_flatMap.mp outer
    obtain ⟨right, hright, rfl⟩ := List.mem_map.mp inner
    rw [Shape.height, Nat.add_comm 1]
    exact Nat.succ_le_succ (max_le (ih hl) (ih hright))

omit [DecidableEq V] [DecidableEq E] in
theorem place_height {a : Shape (Option V)} (ha : a.height ≤ h) (b : Bool) (f : V) :
    (place b f a).height ≤ h + 1 := by
  cases b
  · exact Nat.le_succ_of_le ha
  · simp only [place, ite_true, Shape.height, Nat.zero_max]
    omega

/-- The number of shapes is polynomial in the input lengths at fixed
height, by this exact recurrence. -/
def shapeCount (v j : ℕ) : ℕ → ℕ
  | 0 => j
  | h+1 => j + v * (shapeCount v j h * shapeCount v j h)

omit [DecidableEq V] [DecidableEq E] in
theorem shapes_length (vs js : List V) (h : ℕ) :
    (shapes vs js h).length = shapeCount vs.length js.length h := by
  induction h with
  | zero => simp [shapes, leaves, shapeCount]
  | succ h ih => simp [shapes, leaves, List.length_flatMap, ih, shapeCount]

private theorem flat_le {A B : Type} (s : List A) (g : A → List B) (n : ℕ)
    (h : ∀ a ∈ s, (g a).length ≤ n) : (s.flatMap g).length ≤ s.length * n := by
  rw [List.length_flatMap]
  refine le_trans (List.sum_le_length_nsmul _ n ?_) ?_
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact h a ha
  · rw [List.length_map, smul_eq_mul]

end Menu

omit [DecidableEq E] in
/-- A bound on total menu entries, counting repeats. -/
theorem menu_length (G : Network V E) (es : List E) (c : E → ℚ)
    (vs js ws : List V) (h : ℕ) :
    (menu G es c vs js ws h).length ≤ (vs.length + ws.length) *
      (shapeCount vs.length js.length h * 2 ^ (2 ^ (h+1) - 1)) := by
  rw [← shapes_length vs js h]
  have hm : (modes vs ws).length = vs.length + ws.length := by simp [modes]
  rw [← hm]
  refine le_trans (List.length_filter_le _ _) (flat_le _ _ _ ?_)
  intro q _
  refine flat_le _ _ _ ?_
  intro a ha
  rw [pools, List.length_map]
  refine (Anchor.generate_length _ _ _ _).trans ?_
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide) (place_height (Menu.shape_height ha) q.1 q.2)) _)

omit [DecidableEq E] in
theorem menu_path_length (hl : l ∈ menu G es c vs js ws h) {i : Atom V E} (hi : i ∈ l) :
    i.route.length ≤ 2 * ((h+1) * (es.length + 1)) := by
  obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp hl).1
  obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp hq
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  refine (List.length_filterMap_le _ _).trans ((Anchor.generate_size hz).2 j |>.trans ?_)
  rw [edgeList, List.length_cons, List.length_map]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (place_height (Menu.shape_height ha) q.1 q.2))

end KSum.Facility

/-! Lifting, quoting, and projecting physical paths, including their
harmonic charges. No auxiliary edge survives as a physical charge. -/

namespace KSum.Facility.Menu
open BTree Physical Normalize KSum.Balanced

variable {V E : Type} {G : Network V E} {c : E → ℚ} {es : List E}
    {f : V} {z : Pool V E}

theorem nonneg (hp : ∀ e, 0 ≤ c e) : ∀ e, 0 ≤ weight c e := by
  rintro (_ | e)
  · exact le_rfl
  · exact hp e

theorem complete (he : ∀ e, e ∈ es) : ∀ e, e ∈ edgeList es := by
  rintro (_ | e) <;> simp [edgeList, he]

theorem project_mem {p : List (Option E)} {e : E} :
    e ∈ p.filterMap id ↔ some e ∈ p := by
  simp [List.mem_filterMap]

section Routes

variable [DecidableEq E]

private theorem raise_path {A : Finset E} {x y : V} (f : V) (h : Reach G A x y) :
    Reach (aux G f) (A.image some) (some x) (some y) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e, he, hend⟩ := step
    have hmem : e ∈ A := by simpa [active] using he
    refine .tail ih ⟨some e, by simp [active, hmem], ?_⟩
    rcases hend with h | h <;> simp [aux, h]

theorem raise_route {x y : V} {a : ℝ} (f : V)
    (h : Route G (fun e => (c e : ℝ)) x y a) :
    Route (aux G f) (fun e => (weight c e : ℝ)) (some x) (some y) a := by
  obtain ⟨A, hpath, hcost⟩ := h
  refine ⟨A.image some, raise_path f hpath, ?_⟩
  unfold bill
  rw [Finset.sum_image (Option.some_injective E).injOn]
  exact hcost

theorem zero_site (G : Network V E) (c : E → ℚ) (f : V) :
    Route (aux G f) (fun e => (weight c e : ℝ)) (some f) none 0 :=
  ⟨{none}, .tail .refl ⟨none, by simp [active], Or.inl rfl⟩, by simp [bill, weight]⟩

/-- The artificial edge contracts to a stationary step at the chosen site. -/
theorem project_path {p : List (Option E)} {x y : Option V}
    (h : Reach (aux G f) p.toFinset x y) :
    Reach G (p.filterMap id).toFinset (x.getD f) (y.getD f) := by
  induction h with
  | refl => exact .refl
  | @tail r s _ step ih =>
    obtain ⟨e, he, hend⟩ := step
    cases e with
    | none =>
      have same : r.getD f = s.getD f := by
        simp only [aux, Prod.mk.injEq] at hend
        rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      rw [← same]
      exact ih
    | some e =>
      have hmem : some e ∈ p := by simpa [active] using he
      refine .tail ih ⟨e, by simp [active, hmem], ?_⟩
      simp only [aux, Prod.mk.injEq] at hend
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Prod.eta _).symm
      · exact Or.inr (Prod.eta _).symm

end Routes

section Quote

variable [DecidableEq V] [DecidableEq E]

/-- Quoting never alters the labels or topology needed by a comparison.
Each shortest route is paid for at most its original quoted value. -/
theorem quote (hp : ∀ e, 0 ≤ c e) (he : ∀ e, e ∈ es) {p : BTree V}
    (hr : p.Routed (Route G (fun e => (c e : ℝ)))) :
    ∃ r, quoteShape (Distance.distance G es c) (fun q => (q : ℝ)) p.shape = some r ∧
      r.labels = p.labels ∧ r.height = p.height ∧ r.cost ≤ p.cost := by
  induction p with
  | tip x => exact ⟨.tip x, rfl, rfl, rfl, le_rfl⟩
  | fork x l a r b il ir =>
    obtain ⟨hl, pl, hr, pr⟩ := hr
    obtain ⟨u, hu, lu, du, cu⟩ := il hl
    obtain ⟨v, hv, lv, dv, cv⟩ := ir hr
    obtain ⟨s, hs, _, cs⟩ := Distance.distance_table G es c hp he _ _ _ pl
    obtain ⟨t, ht, _, ct⟩ := Distance.distance_table G es c hp he _ _ _ pr
    refine ⟨.fork x u s v t, ?_, ?_, ?_, ?_⟩
    · simp only [shape, quoteShape, hu, hv, BTree.shape_root, hs, ht]
    · simp [labels, lu, lv]
    · simp [height, du, dv]
    · exact add_le_add (add_le_add (add_le_add cu cs) cv) ct

omit [DecidableEq V] [DecidableEq E] in
private theorem cost_nonneg {p : BTree V} (hn : p.Nonneg) : 0 ≤ p.cost := by
  induction p with
  | tip => exact le_rfl
  | fork x l a r b hl hr =>
    obtain ⟨nl, ha, nr, hb⟩ := hn
    exact add_nonneg (add_nonneg (add_nonneg (hl nl) ha) (hr nr)) hb

theorem generated [Fintype E] (hp : ∀ e, 0 ≤ c e) (he : ∀ e, e ∈ es) {p : BTree V}
    (hr : p.Routed (Route G (fun e => (c e : ℝ)))) :
    ∃ z ∈ Anchor.generate G es c p.shape,
      inside z.1.toFinset p.labels.toFinset ∧
      spans (pairs V) z.1.toFinset p.labels.toFinset ∧
      routed G z.1.toFinset (fun j => (z.2 j).toFinset) ∧
      potential Finset.univ (fun e => (c e : ℝ))
        (tags z.1.toFinset (fun j => (z.2 j).toFinset)) ≤ Real.log 4 * p.cost := by
  obtain ⟨r, hq, hlabels, hh, hc⟩ := quote hp he hr
  obtain ⟨u, hu, hi, hs, hp', hb⟩ := Anchor.generate_good hp hq hh.le
  rw [hlabels] at hi hs
  have hn : 0 ≤ p.cost := cost_nonneg (FacilityDecomp.routed_nonneg
    (fun e => Rat.cast_nonneg.mpr (hp e)) hr)
  exact ⟨u, hu, hi, hs, hp', hb.trans ((mul_le_mul_of_nonneg_left hc
    (Anchor.bound_nonneg _)).trans (mul_le_mul_of_nonneg_right (Anchor.bound_le_log _) hn))⟩

end Quote

section Back

variable [DecidableEq V] [DecidableEq E]

theorem atom_ends {i : Atom V E} (hi : i ∈ (unpack f z).toFinset) :
    i.ends ∈ z.1.toFinset ∧ atom f z i.ends = i := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  exact ⟨List.mem_toFinset.mpr hj, rfl⟩

theorem atom_mem {j : Link V} (hj : j ∈ z.1.toFinset) :
    atom f z j ∈ (unpack f z).toFinset :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, List.mem_toFinset.mp hj, rfl⟩)

theorem span_atoms {T : Finset (Option V)}
    (hs : spans (pairs (Option V)) z.1.toFinset T) :
    spans (graph V E) (unpack f z).toFinset T := by
  intro x hx y hy
  apply lift_witness_reach (graph V E) (pairs (Option V)) _ (hs _ hx _ hy)
  intro j hj
  exact .tail .refl ⟨atom f z j, by simp only [active, decide_eq_true_eq]; exact atom_mem hj,
    Or.inl rfl⟩

theorem inside_atoms {T : Finset (Option V)} (hi : inside z.1.toFinset T) :
    nodes (graph V E) (unpack f z).toFinset ⊆ T := by
  intro x hx
  obtain ⟨i, hm, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨l, r⟩ := hi _ (atom_ends hm).1
  rcases Finset.mem_insert.mp hx with h | h
  · exact h.symm ▸ l
  · exact (Finset.mem_singleton.mp h).symm ▸ r

/-- A projected user of an original edge comes from a unique ordered
pair whose auxiliary support used the tagged copy of that edge. -/
theorem users_le (f : V) (z : Pool V E) (e : E) :
    (Ledger.users support (unpack f z).toFinset e).card ≤
      (tags z.1.toFinset (fun j => (z.2 j).toFinset) (some e)).card := by
  apply Finset.card_le_card_of_injOn Atom.ends
  · intro i hi
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, heq⟩ := atom_ends hm
    refine Finset.mem_filter.mpr ⟨hj, List.mem_toFinset.mpr ?_⟩
    rw [← heq] at he
    exact project_mem.mp (List.mem_toFinset.mp he)
  · intro i hi j hj eq
    have h₁ := (atom_ends (Finset.mem_filter.mp hi).1).2
    have h₂ := (atom_ends (Finset.mem_filter.mp hj).1).2
    exact h₁.symm.trans ((congrArg (atom f z) eq).trans h₂)

theorem project_potential [Fintype E] (hp : ∀ e, 0 ≤ c e) (f : V) (z : Pool V E) :
    potential Finset.univ (fun e => (c e : ℝ)) (Ledger.users support (unpack f z).toFinset) ≤
      potential Finset.univ (fun e => (weight c e : ℝ))
        (tags z.1.toFinset (fun j => (z.2 j).toFinset)) := by
  unfold potential
  rw [Fintype.sum_option]
  simp only [weight, Rat.cast_zero, zero_mul, zero_add]
  exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
    (H_mono (users_le f z e)) (Rat.cast_nonneg.mpr (hp e))

end Back
end KSum.Facility.Menu

/-!
# Shape correspondence, exact link count and the red row

Every generated branch on customer labels has a customer key, and a
single top join with the extra site label creates exactly one red link.
This is a statement about the explicit output list of the generator,
independent of which anchor choices realize the harmonic estimate.
-/

namespace KSum.Facility.Menu
open BTree Physical Normalize

variable {V E : Type} {p : BTree V} {a : ℝ} {f : V} {b : Bool}
    {vs js : List V} {h : ℕ}

def raised : BTree V → BTree (Option V)
  | .tip x => .tip (some x)
  | .fork x l u r v => .fork (some x) (raised l) u (raised r) v

def prepared (b : Bool) (f : V) (p : BTree V) (a : ℝ) :=
  if b then BTree.fork (some f) (.tip none) 0 (raised p) a else raised p

def selected (b : Bool) (f : V) : Option V := if b then some f else none

theorem raised_root (p : BTree V) : (raised p).root = some p.root := by
  cases p <;> rfl

theorem raised_cost (p : BTree V) : (raised p).cost = p.cost := by
  induction p with
  | tip => rfl
  | fork x l u r v hl hr => simp only [raised, cost, hl, hr]

theorem prepared_shape (b : Bool) (f : V) (p : BTree V) (a : ℝ) :
    (prepared b f p a).shape = place b f (raised p).shape := by cases b <;> rfl

theorem prepared_cost (b : Bool) (f : V) (p : BTree V) (a : ℝ) :
    (prepared b f p a).cost = if b then a + p.cost else p.cost := by
  cases b <;> simp [prepared, cost, raised_cost, add_comm]

theorem raised_labels (p : BTree V) : (raised p).labels = p.labels.map some := by
  induction p with
  | tip => rfl
  | fork x l u r v hl hr => simp only [raised, labels, hl, hr, List.map_append]

theorem prepared_labels [DecidableEq V] (b : Bool) (f : V) (p : BTree V) (a : ℝ) :
    (prepared b f p a).labels.toFinset =
      if b then ground p.labels.toFinset else clients p.labels.toFinset := by
  have eq : (raised p).labels.toFinset = clients p.labels.toFinset := by
    ext x
    simp [raised_labels, clients]
  cases b
  · exact eq
  · change (none :: (raised p).labels).toFinset = ground p.labels.toFinset
    rw [List.toFinset_cons, eq]
    rfl

theorem raised_shape_mem (hv : ∀ v, v ∈ vs) (hp : p.height ≤ h)
    (hj : ∀ x ∈ p.labels, x ∈ js) : (raised p).shape ∈ shapes vs js h := by
  have leaf (x : V) (hx : x ∈ js) (n : ℕ) : Shape.leaf (some x) ∈ shapes vs js n := by
    have hm : Shape.leaf (some x) ∈ leaves js := List.mem_map.mpr ⟨x, hx, rfl⟩
    cases n
    · exact hm
    · exact List.mem_append.mpr (Or.inl hm)
  induction p generalizing h with
  | tip x => exact leaf x (hj x (List.mem_singleton_self _)) h
  | fork x l u r v hl hr =>
    rw [height] at hp
    cases h with
    | zero => omega
    | succ h =>
      have a := hl (h := h) (by omega) (fun y hy => hj y (List.mem_append.mpr (Or.inl hy)))
      have b := hr (h := h) (by omega) (fun y hy => hj y (List.mem_append.mpr (Or.inr hy)))
      exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨x, hv x,
        List.mem_flatMap.mpr ⟨_, a, List.mem_map.mpr ⟨_, b, rfl⟩⟩⟩))

section Routed

variable [DecidableEq E] {G : Network V E} {c : E → ℚ}

theorem raised_routed (f : V) (hr : p.Routed (Route G (fun e => (c e : ℝ)))) :
    (raised p).Routed (Route (aux G f) (fun e => (weight c e : ℝ))) := by
  induction p with
  | tip => trivial
  | fork x l u r v hl hr' =>
    obtain ⟨pl, al, pr, ar⟩ := hr
    refine ⟨hl pl, ?_, hr' pr, ?_⟩
    · rw [raised_root]
      exact raise_route f al
    · rw [raised_root]
      exact raise_route f ar

theorem prepared_routed (hr : p.Routed (Route G (fun e => (c e : ℝ))))
    (ha : b = true → Route G (fun e => (c e : ℝ)) f p.root a) :
    (prepared b f p a).Routed (Route (aux G f) (fun e => (weight c e : ℝ))) := by
  cases b
  · exact raised_routed f hr
  · refine ⟨trivial, zero_site G c f, raised_routed f hr, ?_⟩
    rw [raised_root]
    exact raise_route f (ha rfl)

end Routed

def flag (j : Link V) := j.1.isNone || j.2.isNone

/-- Characterize all red links without any uniqueness premise about
ordinary links or the physical routes. -/
structure Trace (b : Bool) (n : ℕ) (L : List (Link V)) : Prop where
  count : L.length = n - (if b then 0 else 1)
  plain : b = false → ∀ j ∈ L, flag j = false
  red : b = true → ∃ j ∈ L, flag j = true ∧ ∀ k ∈ L, flag k = true → k = j

section Emit

variable [DecidableEq V] {N : Network (Option V) (Option E)}
    {es : List (Option E)} {w : Option E → ℚ} {s : Anchor.Branch (Option V) (Option E)}
    {z : Pool V E}

private theorem joined {x : Option V} {A B : Shape (Option V)}
    (hs : s ∈ Anchor.enumerate N es w (.join x A B)) :
    ∃ l ∈ Anchor.enumerate N es w A, ∃ r ∈ Anchor.enumerate N es w B,
      s.links = (l.key,r.key) :: (l.links ++ r.links) ∧ (s.key = l.key ∨ s.key = r.key) := by
  rw [Anchor.enumerate] at hs
  split at hs
  · obtain ⟨l, hl, hrest⟩ := List.mem_flatMap.mp hs
    obtain ⟨r, hr, hrow⟩ := List.mem_flatMap.mp hrest
    refine ⟨l, hl, r, hr, ?_⟩
    rcases List.mem_cons.mp hrow with h | h
    · subst s
      exact ⟨rfl, Or.inl rfl⟩
    · rw [List.mem_singleton.mp h]
      exact ⟨rfl, Or.inr rfl⟩
  · simp at hs

private theorem branch (hs : s ∈ Anchor.enumerate N es w (raised p).shape) :
    s.links.length + 1 = p.labels.length ∧ s.key.isNone = false ∧
      ∀ j ∈ s.links, flag j = false := by
  induction p generalizing s with
  | tip x =>
    rw [List.mem_singleton.mp hs]
    simp [Anchor.leaf, labels]
  | fork x l a r d il ir =>
    obtain ⟨u, hu, v, hv, links, key⟩ := joined hs
    obtain ⟨cu, ku, bu⟩ := il hu
    obtain ⟨cv, kv, bv⟩ := ir hv
    refine ⟨?_, ?_, ?_⟩
    · rw [links, List.length_cons, List.length_append, labels, List.length_append]
      omega
    · rcases key with h | h
      · rwa [h]
      · rwa [h]
    · intro j hj
      rw [links, List.mem_cons, List.mem_append] at hj
      rcases hj with rfl | h | h
      · simp [flag, ku, kv]
      · exact bu j h
      · exact bv j h

theorem trace (hz : z ∈ Anchor.generate N es w (place b f (raised p).shape)) :
    Trace b p.labels.length z.1 := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
  change Trace b p.labels.length s.links
  cases b
  · obtain ⟨hc, _, hb⟩ := branch (p := p) hs
    exact ⟨by simp [← hc], fun _ => hb, by simp⟩
  · obtain ⟨l, hl, r, hr, links, _⟩ := joined hs
    have left : l = Anchor.leaf none := List.mem_singleton.mp hl
    obtain ⟨hc, _, hb⟩ := branch (p := p) hr
    rw [links, left]
    change Trace true p.labels.length ((none, r.key) :: ([] ++ r.links))
    rw [List.nil_append]
    refine ⟨by simp [hc], by simp, fun _ =>
      ⟨(none, r.key), List.mem_cons_self, rfl, fun k hk hflag => ?_⟩⟩
    exact (List.mem_cons.mp hk).resolve_right
      (fun h => Bool.false_ne_true ((hb k h).symm.trans hflag))

end Emit
end KSum.Facility.Menu

/-!
# Completeness of the facility menu

The same finite menu contains a physical witness block for each eligible
ordinary or site-bearing comparison piece. Nonnegative edge prices on a possibly
disconnected graph suffice. All prices in the generator are rational and all
routes are obtained from the explicit network.
-/

namespace KSum.Facility
open BTree KSum.Balanced Physical Normalize

variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {es : List E} {c : E → ℚ} {vs js ws : List V}
    {h : ℕ} {p : BTree V} {f : V} {a : ℝ}

namespace Menu

variable {z : Pool V E} {b : Bool} {n : ℕ}

theorem Trace.red_card (t : Trace b n z.1) (f : V) :
    (reds (unpack f z).toFinset).card = if b then 1 else 0 := by
  cases b
  · have he : reds (unpack f z).toFinset = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact Bool.false_ne_true ((t.plain rfl j hj).symm.trans hc)
    rw [he]
    rfl
  · obtain ⟨j, hj, hc, hu⟩ := t.red rfl
    have he : reds (unpack f z).toFinset = {atom f z j} := by
      ext i
      constructor
      · intro hi
        obtain ⟨hm, hcol⟩ := Finset.mem_filter.mp hi
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
        rw [hu k hk hcol]
        exact Finset.mem_singleton_self _
      · intro hi
        rw [Finset.mem_singleton.mp hi]
        exact Finset.mem_filter.mpr ⟨atom_mem (List.mem_toFinset.mpr hj), hc⟩
    rw [he]
    simp

theorem Trace.fee (t : Trace b n z.1) (f : V) (φ : V → ℚ) :
    (∑ i ∈ (unpack f z).toFinset, (opening φ i : ℝ)) =
      if b then (φ f : ℝ) else 0 := by
  calc
    _ = ∑ i ∈ (unpack f z).toFinset, if color i = true then (φ f : ℝ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      by_cases hc : color (atom f z j) = true <;> simp [opening, hc]
      rfl
    _ = ∑ _i ∈ reds (unpack f z).toFinset, (φ f : ℝ) := by
      rw [reds, Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_const, t.red_card]
      cases b <;> simp

theorem Trace.good {K J W : Finset V} (t : Trace b n z.1) (hK : K ⊆ J)
    (hf : b = true → f ∈ W)
    (hi : inside z.1.toFinset (if b then ground K else clients K))
    (hr : routed (aux G f) z.1.toFinset (fun j => (z.2 j).toFinset)) :
    ∀ i ∈ unpack f z, Good G J W i := by
  have sub : (if b then ground K else clients K) ⊆ ground J := by
    have h : clients K ⊆ clients J := Finset.image_mono _ hK
    cases b
    · exact h.trans (Finset.subset_insert ..)
    · exact Finset.insert_subset_insert _ h
  intro i him
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp him
  have hm := List.mem_toFinset.mpr hj
  refine ⟨sub (hi j hm).1, sub (hi j hm).2, fun hc => ?_, project_path (hr j hm)⟩
  apply hf
  cases b
  · exact (Bool.false_ne_true ((t.plain rfl j hj).symm.trans hc)).elim
  · rfl

omit [DecidableEq V] [DecidableEq E] in
private theorem mode_mem (hv : ∀ v, v ∈ vs) (hw : b = true → f ∈ ws) :
    (b, f) ∈ modes vs ws := by
  cases b
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨f, hv f, rfl⟩))
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨f, hw rfl, rfl⟩))

private theorem offer [Fintype E] (hp : ∀ e, 0 ≤ c e) (he : ∀ e, e ∈ es)
    (hv : ∀ v, v ∈ vs) (φ : V → ℚ)
    (hr : p.Routed (Route G (fun e => (c e : ℝ)))) (hn : p.labels.Nodup)
    (hj : p.labels.toFinset ⊆ js.toFinset) (hh : p.height ≤ h)
    (minSize : b = false → 2 ≤ p.labels.length) (hw : b = true → f ∈ ws.toFinset)
    (stem : b = true → Route G (fun e => (c e : ℝ)) f p.root a) :
    ∃ B, Offers G js.toFinset ws.toFinset c φ (menu G es c vs js ws h)
      p.labels.toFinset (selected b f) (if b then a + p.cost else p.cost) B := by
  obtain ⟨z, hz, hi, hs, paths, hpot⟩ :=
    generated (nonneg hp) (complete he) (prepared_routed hr stem)
  rw [prepared_shape] at hz
  rw [prepared_labels] at hi hs
  rw [prepared_cost] at hpot
  have info := trace hz
  have good := info.good hj hw hi paths
  have len : (unpack f z).length = p.labels.length - (if b then 0 else 1) := by
    rw [unpack, List.length_map, info.count]
  have arity : 0 < (unpack f z).length ∧ (unpack f z).length ≤ 2 ^ h := by
    rw [len]
    have hl := FacilityDecomp.labels_pos p
    have hu := p.labels_len_le.trans (Nat.pow_le_pow_right (by decide) hh)
    cases b
    · have := minSize rfl
      simp only [Bool.false_eq_true, ite_false]
      omega
    · simpa using And.intro hl hu
  have hm : (b, f) ∈ modes vs ws := mode_mem hv (fun h => List.mem_toFinset.mp (hw h))
  have shape := raised_shape_mem hv hh (fun x hx =>
    List.mem_toFinset.mp (hj (List.mem_toFinset.mpr hx)))
  have mem : unpack f z ∈ menu G es c vs js ws h := by
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨(b, f), hm, ?_⟩,
      (accept_iff _ _ _ _ _).mpr ⟨arity, good⟩⟩
    exact List.mem_flatMap.mpr ⟨_, shape, List.mem_map.mpr ⟨z, hz, rfl⟩⟩
  have sel : (selected b f).isSome = b := by cases b <;> rfl
  refine ⟨(unpack f z).toFinset, ⟨_, mem, rfl⟩,
    fun i hmem => good i (List.mem_toFinset.mp hmem), ?_, ?_, ?_, ?_, ?_⟩
  · rw [sel]
    exact span_atoms hs
  · rw [sel]
    exact inside_atoms hi
  · rw [sel, List.toFinset_card_of_nodup hn]
    exact (List.toFinset_card_le _).trans len.le
  · rw [sel]
    exact info.red_card _
  · unfold energy Ledger.energy
    rw [info.fee]
    have fees : ((selected b f).map (fun v => (φ v : ℝ))).getD 0 =
        if b then (φ f : ℝ) else 0 := by cases b <;> rfl
    rw [fees]
    exact add_le_add_left ((project_potential hp f z).trans hpot) _

/-- The exponent of this menu-size estimate depends on the fixed
precision parameter. It does not bound the cost of a full search. -/
theorem shapeCount_le (v j h : ℕ) :
    shapeCount v j h ≤ (v + j + 1) ^ (2 ^ (h+1) - 1) := by
  induction h with
  | zero => simp [shapeCount]; omega
  | succ h ih =>
    let n := v + j + 1
    let d := 2 ^ (h+1) - 1
    have hpos : 0 < 2 ^ (h+1) := by positivity
    have hd : 2 ^ (h+1+1) - 1 = 1 + (d + d) := by
      rw [pow_succ]
      dsimp [d]
      omega
    have hp : 1 ≤ n ^ d * n ^ d := by
      have hn : 0 < n := Nat.succ_pos _
      exact Nat.succ_le_of_lt (by positivity)
    rw [shapeCount, hd, pow_add, pow_one, pow_add]
    calc
      _ ≤ j * (n ^ d * n ^ d) + v * (n ^ d * n ^ d) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right j hp) (Nat.mul_le_mul_left _ (Nat.mul_le_mul ih ih))
      _ ≤ _ := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega)

end Menu

variable [Fintype E]

/-- Ordinary comparison block with no red witness. -/
theorem menu_ordinary (hp : ∀ e, 0 ≤ c e) (he : ∀ e, e ∈ es)
    (hv : ∀ v, v ∈ vs) (φ : V → ℚ) (ws : List V)
    (hr : p.Routed (Route G (fun e => (c e : ℝ)))) (hn : p.labels.Nodup)
    (hj : p.labels.toFinset ⊆ js.toFinset) (hh : p.height ≤ h)
    (h2 : 2 ≤ p.labels.length) :
    ∃ B, Offers G js.toFinset ws.toFinset c φ (menu G es c vs js ws h)
      p.labels.toFinset none p.cost B :=
  Menu.offer (b := false) (f := p.root) (a := 0) hp he hv φ hr hn hj hh
    (fun _ => h2) (by simp) (by simp)

/-- A site block contains one red witness even if its physical support
is empty. Its opening fee appears exactly once, outside the log factor. -/
theorem menu_facility (hp : ∀ e, 0 ≤ c e) (he : ∀ e, e ∈ es)
    (hv : ∀ v, v ∈ vs) (φ : V → ℚ)
    (hr : p.Routed (Route G (fun e => (c e : ℝ)))) (hn : p.labels.Nodup)
    (hj : p.labels.toFinset ⊆ js.toFinset) (hh : p.height ≤ h)
    (hw : f ∈ ws.toFinset) (stem : Route G (fun e => (c e : ℝ)) f p.root a) :
    ∃ B, Offers G js.toFinset ws.toFinset c φ (menu G es c vs js ws h)
      p.labels.toFinset (some f) (a + p.cost) B :=
  Menu.offer (b := true) hp he hv φ hr hn hj hh (by simp) (fun _ => hw) (fun _ => stem)

/-- Direct interface to the segments of FacilityDecomp.comparison. -/
theorem menu_segment (hp : ∀ e, 0 ≤ c e) (he : ∀ e, e ∈ es)
    (hv : ∀ v, v ∈ vs) (φ : V → ℚ) {s : FacilityDecomp.Segment V} {K : Finset V}
    (v : s.Valid G (fun e => (c e : ℝ)) h f K) (hk : K ⊆ js.toFinset)
    (hw : f ∈ ws.toFinset) :
    (∃ B, Offers G js.toFinset ws.toFinset c φ (menu G es c vs js ws h)
      s.head.labels.toFinset (some f) (s.stem + s.head.cost) B) ∧
    ∀ t ∈ s.tail, ∃ B, Offers G js.toFinset ws.toFinset c φ (menu G es c vs js ws h)
      t.labels.toFinset none t.cost B := by
  have sub (t : BTree V) (ht : t ∈ s.trees) : t.labels.toFinset ⊆ js.toFinset :=
    fun x hx => hk ((v.each t ht).inside x (List.mem_toFinset.mp hx))
  constructor
  · have small := v.each s.head List.mem_cons_self
    exact menu_facility hp he hv φ small.routed small.distinct (sub _ List.mem_cons_self)
      small.height hw v.access
  · intro t ht
    have hm : t ∈ s.trees := List.mem_cons.mpr (Or.inr ht)
    have small := v.each t hm
    exact menu_ordinary hp he hv φ ws small.routed small.distinct (sub t hm)
      small.height (v.ordinary t ht)

end KSum.Facility
