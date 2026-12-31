import Steiner.Balance

/-!
# Quantitative consequences of the partition of exchanges

The ledger can use one common physical edge table or disjoint copies
of edges. In either case, opening charges are indexed by witness IDs.
-/

namespace KSum.Balanced

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable {G : Network V E} {T : Finset V} {o : V} {R X Y : Finset E}
variable {p : ℕ} {P : Finset (Finset E)} {S : Finset (Finset (Finset E) × Finset E)}
variable {a : Finset (Finset E) × Finset E}

namespace Grouping

theorem oldSubset (s : Grouping G T R X p P S) (ha : a ∈ S) : a.2 ⊆ X := by
  rw [← s.removed]
  exact Finset.subset_biUnion_of_mem _ ha

theorem blockSubset (s : Grouping G T R X p P S) (ha : a ∈ S) : a.1 ⊆ P := by
  rw [← s.groups]
  exact Finset.subset_biUnion_of_mem _ ha

theorem newSubset (s : Grouping G T R X p P S) (z : Pieces G R p Y P) (ha : a ∈ S) :
    edgeUnion a.1 ⊆ Y := by
  rw [← z.cover, ← s.inserted]
  exact Finset.subset_biUnion_of_mem (fun i => edgeUnion i.1) ha

theorem card_le (s : Grouping G T R X p P S) : S.card ≤ X.card := by
  rw [← s.removed, Finset.card_biUnion s.removedDisjoint, Finset.card_eq_sum_ones S]
  exact Finset.sum_le_sum fun i hi => Finset.card_pos.mpr (s.oldNonempty i hi)

theorem exchange_bound (s : Grouping G T R X p P S) (z : Pieces G R p Y P) (ha : a ∈ S) :
    a.2.card ≤ p * (p + 1) := by
  rw [s.size a ha]
  calc
    (edgeUnion a.1).card ≤ ∑ C ∈ a.1, C.card := Finset.card_biUnion_le (t := id)
    _ ≤ ∑ _C ∈ a.1, p := Finset.sum_le_sum fun C hC => z.size C (s.blockSubset ha hC)
    _ = p * a.1.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (s.few a ha)

/-- The hard budget holds at every exchanged tree, including when several
red IDs are copies of the same physical opening. -/
theorem preserves_red (s : Grouping G T R X p P S) (z : Instance G T o R X Y p P)
    (ha : a ∈ S) : red R ((X \ a.2) ∪ edgeUnion a.1) = red R X := by
  have disj : Disjoint ((X \ a.2) ∩ R) (edgeUnion a.1 ∩ R) :=
    z.apart.mono (Finset.inter_subset_left.trans Finset.sdiff_subset)
      (Finset.inter_subset_left.trans (s.newSubset z.pieces ha))
  have eq : (X \ a.2) ∩ R = (X ∩ R) \ (a.2 ∩ R) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  unfold red
  rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint disj, eq]
  have color := s.color a ha
  unfold red at color
  rw [← color]
  exact Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_inter_right (s.oldSubset ha))

/-- Sum a separate lower bound for each exchange. No independence of
simultaneous exchanges is assumed. -/
theorem aggregate (s : Grouping G T R X p P S)
    (old : E → ℝ) (fresh : Finset E → ℝ) (g : ℝ) (hg : 0 ≤ g)
    (h : ∀ i ∈ S, (∑ j ∈ i.2, old j) - (∑ C ∈ i.1, fresh C) ≤ g) :
    (∑ j ∈ X, old j) - (∑ C ∈ P, fresh C) ≤ (X.card : ℝ) * g := by
  have hsum := Finset.sum_le_card_nsmul _ _ _ h
  rw [Finset.sum_sub_distrib, ← Finset.sum_biUnion s.removedDisjoint,
    ← Finset.sum_biUnion s.groupsDisjoint, s.removed, s.groups, nsmul_eq_mul] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s.card_le) hg)

end Grouping

namespace Ledger

variable {F : Type} [DecidableEq F]
variable (pool : Finset F) (price : F → ℝ) (paths : E → Finset F) (fee : E → ℝ)

def users (U : Finset E) (e : F) : Finset E := U.filter fun j => e ∈ paths j

noncomputable def energy (U : Finset E) : ℝ :=
  potential pool price (users paths U) + ∑ j ∈ U, fee j

noncomputable def bill (U : Finset E) : ℝ :=
  billed pool price (users paths U) + ∑ j ∈ U, fee j

noncomputable def augmented (U : Finset E) (j : E) : ℝ :=
  share pool price (users paths U) j + fee j

omit [DecidableEq E] in
theorem bill_le (hp : ∀ e ∈ pool, 0 ≤ price e) (U : Finset E) :
    bill pool price paths fee U ≤ energy pool price paths fee U :=
  add_le_add_left (billed_le_potential _ _ _ hp) _

theorem augmented_sum (U : Finset E) :
    ∑ j ∈ U, augmented pool price paths fee U j = bill pool price paths fee U := by
  unfold augmented bill
  rw [Finset.sum_add_distrib, sum_share pool price (users paths U) U (fun _ _ => Finset.filter_subset _ _)]

/-- Removing an occurrence refunds its entire opening charge. Its physical
route releases at least its uniform share at the former loads. -/
theorem refund (hp : ∀ e ∈ pool, 0 ≤ price e) {D U : Finset E} (hs : D ⊆ U) :
    (∑ j ∈ D, augmented pool price paths fee U j) ≤
      energy pool price paths fee U - energy pool price paths fee (U \ D) := by
  have eq : users paths (U \ D) = fun e => users paths U e \ D := by
    funext e
    ext j
    simp only [users, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  unfold augmented energy
  rw [Finset.sum_add_distrib, eq, Finset.sum_sdiff_eq_sub hs]
  linarith only [refund_le_potential_drop pool price (users paths U) D hp]

/-- Union is subadditive on the edge potential, even for overlapping
physical paths. Disjoint witness IDs give exact additivity of fees. -/
theorem union_le (hp : ∀ e ∈ pool, 0 ≤ price e) {U I : Finset E} (h : Disjoint U I) :
    energy pool price paths fee (U ∪ I) ≤
      energy pool price paths fee U + energy pool price paths fee I := by
  unfold energy potential
  rw [Finset.sum_union h, add_add_add_comm (∑ e ∈ pool, price e * H (users paths U e).card),
    ← Finset.sum_add_distrib]
  refine add_le_add_left (Finset.sum_le_sum ?_) _
  intro e he
  have eq : users paths (U ∪ I) e = users paths U e ∪ users paths I e := by
    simp [users, Finset.filter_union]
  rw [eq, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((H_mono (Finset.card_union_le _ _)).trans (H_subadd _ _)) (hp e he)

theorem pieces_le (hp : ∀ e ∈ pool, 0 ≤ price e) {A : Finset (Finset E)}
    (hs : (A : Set (Finset E)).PairwiseDisjoint id) :
    energy pool price paths fee (edgeUnion A) ≤ ∑ C ∈ A, energy pool price paths fee C := by
  induction A using Finset.induction_on with
  | empty => simp [edgeUnion, energy, potential, users]
  | @insert C A hc ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at hs
    have hdis : Disjoint C (edgeUnion A) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun j hj =>
        hs.2 j hj (fun eq => hc (eq.symm ▸ hj))
    unfold edgeUnion
    rw [Finset.biUnion_insert, Finset.sum_insert hc]
    exact (union_le pool price paths fee hp hdis).trans (add_le_add_right (ih hs.1) _)

theorem move_drop (hp : ∀ e ∈ pool, 0 ≤ price e)
    (s : Grouping G T R X p P S) (z : Instance G T o R X Y p P) (ha : a ∈ S) :
    (∑ j ∈ a.2, augmented pool price paths fee X j) -
      (∑ C ∈ a.1, energy pool price paths fee C) ≤
      energy pool price paths fee X - energy pool price paths fee ((X \ a.2) ∪ edgeUnion a.1) := by
  have hd := refund pool price paths fee hp (s.oldSubset ha)
  have hi := pieces_le pool price paths fee hp
    (z.pieces.disjoint.subset (Finset.coe_subset.mpr (s.blockSubset ha)))
  have hu := union_le pool price paths fee hp
    (z.apart.mono (Finset.sdiff_subset : X \ a.2 ⊆ X) (s.newSubset z.pieces ha))
  linarith only [hd, hi, hu]

/-- The group estimates use the old ledger throughout. A bound on the
best single move therefore suffices for the entire comparison. -/
theorem gain (hp : ∀ e ∈ pool, 0 ≤ price e)
    (s : Grouping G T R X p P S) (z : Instance G T o R X Y p P) (g : ℝ) (hg : 0 ≤ g)
    (h : ∀ i ∈ S, energy pool price paths fee X -
      energy pool price paths fee ((X \ i.2) ∪ edgeUnion i.1) ≤ g) :
    bill pool price paths fee X - (∑ C ∈ P, energy pool price paths fee C) ≤
      (X.card : ℝ) * g := by
  rw [← augmented_sum]
  exact s.aggregate _ _ _ hg fun i hi => (move_drop pool price paths fee hp s z hi).trans (h i hi)

/-- There is a single exchange witnessing the gain inequality. Negative
gains are replaced by zero, the option of leaving the tree unchanged. -/
theorem exists_gain (hp : ∀ e ∈ pool, 0 ≤ price e)
    (s : Grouping G T R X p P S) (z : Instance G T o R X Y p P) (hx : X.Nonempty) :
    ∃ i ∈ S, bill pool price paths fee X - (∑ C ∈ P, energy pool price paths fee C) ≤
      (X.card : ℝ) * max 0 (energy pool price paths fee X -
        energy pool price paths fee ((X \ i.2) ∪ edgeUnion i.1)) := by
  have hs : S.Nonempty := by
    rw [← s.removed] at hx
    obtain ⟨j, hj⟩ := hx
    obtain ⟨i, hi, _⟩ := Finset.mem_biUnion.mp hj
    exact ⟨i, hi⟩
  let d (i : Finset (Finset E) × Finset E) :=
    energy pool price paths fee X - energy pool price paths fee ((X \ i.2) ∪ edgeUnion i.1)
  obtain ⟨i, hi, best⟩ := Finset.exists_max_image S d hs
  exact ⟨i, hi, gain pool price paths fee hp s z (max 0 (d i)) (le_max_left ..)
    (fun j hj => (best j hj).trans (le_max_right ..))⟩

end Ledger

namespace Descent

/-- Across h*n steps, the opening term at the two ends cancels exactly.
Padding a stopped trace by repetitions is permitted when its local gain
bound holds with zero drop. -/
theorem average {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    (C F comparison : ℝ) (energy cost : ℕ → ℝ)
    (start : energy 0 ≤ 2 * C + F) (last : C + F ≤ energy (h*n))
    (step : ∀ i < h*n, cost i - comparison ≤ (n : ℝ) * (energy i - energy (i+1))) :
    ∃ i < h*n, cost i ≤ comparison + C / (h : ℝ) := by
  have hpos : (0 : ℝ) < h := by exact_mod_cast hh
  have nne : (0 : ℝ) ≤ n := by positivity
  have bound : energy 0 - energy (h*n) ≤ C := by linarith only [start, last]
  have total := Finset.sum_le_sum (s := Finset.range (h*n))
    (fun i hi => step i (Finset.mem_range.mp hi))
  rw [← Finset.mul_sum, Finset.sum_range_sub'] at total
  have cap := total.trans (mul_le_mul_of_nonneg_left bound nne)
  have scale : (n : ℝ) * C = (∑ _i ∈ Finset.range (h*n), C / (h : ℝ)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
    field_simp
  rw [scale] at cap
  obtain ⟨i, hi, hs⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr
    (Nat.mul_pos hh hn).ne') cap
  exact ⟨i, Finset.mem_range.mp hi, by linarith only [hs]⟩

/-- Convert the comparison price to the target guarantee. No division by
the optimum edge price is involved, so zero cost is included. -/
theorem guarantee {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {C F ε : ℝ} (hc : 0 ≤ C) (he : 8 ≤ (h : ℝ) * ε) (energy cost : ℕ → ℝ)
    (start : energy 0 ≤ 2 * C + F) (last : C + F ≤ energy (h*n))
    (step : ∀ i < h*n,
      cost i - (Real.log 4 * (1 + 1 / (h : ℝ)) * C + F) ≤
        (n : ℝ) * (energy i - energy (i+1))) :
    ∃ i < h*n, cost i ≤ (Real.log 4 + ε) * C + F := by
  obtain ⟨i, hi, hs⟩ := average hh hn C F _ energy cost start last step
  have hpos : (0 : ℝ) < h := by exact_mod_cast hh
  have coeff : (Real.log 4 + 1) / (h : ℝ) ≤ ε := by
    rw [div_le_iff₀ hpos]
    linarith only [log_four_bounds.2, he]
  refine ⟨i, hi, hs.trans ?_⟩
  calc
    _ = Real.log 4 * C + F + ((Real.log 4 + 1) / (h : ℝ)) * C := by ring
    _ ≤ Real.log 4 * C + F + ε * C :=
      add_le_add_right (mul_le_mul_of_nonneg_right coeff hc) _
    _ = _ := by ring

end Descent
end KSum.Balanced

/-!
# One executable search step for the facility problem

A menu is a list of blocks, each a list of witness IDs. Each ID has
fixed endpoints, a support and an opening charge (zero for a blue ID).
The enumerator can revisit the same block. Only the set of active IDs
is charged, and the resulting tree and exact red budget are tested.
Neither an optimum nor a partition of exchanges is an algorithm input.
-/

namespace KSum.Balanced.Search

variable {V E W : Type} [DecidableEq V] [DecidableEq E] [DecidableEq W]

/-- Enumerate all concatenations of at most b entries. Empty slots are
allowed; this avoids a powerset of the menu or the current tree. -/
def joins (menu : List (List E)) : ℕ → List (List E)
  | 0 => [[]]
  | b+1 =>
    let prev := joins menu b
    prev ++ menu.flatMap fun l => prev.map fun t => l ++ t

omit [DecidableEq E] in
theorem joins_length (menu : List (List E)) (b : ℕ) :
    (joins menu b).length = (menu.length + 1) ^ b := by
  induction b with
  | zero => simp [joins]
  | succ b ih =>
    simp only [joins, List.length_append, List.length_flatMap, List.length_map, ih,
      List.map_const', List.sum_replicate, smul_eq_mul]
    ring

omit [DecidableEq E] in
theorem joins_source {menu : List (List E)} {b : ℕ} {u : List E}
    (hu : u ∈ joins menu b) {x : E} (hx : x ∈ u) :
    ∃ l ∈ menu, x ∈ l := by
  induction b generalizing u with
  | zero => simp [joins] at hu; simp [hu] at hx
  | succ b ih =>
    rw [joins] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact ih hu hx
    obtain ⟨l, hl, hm⟩ := List.mem_flatMap.mp hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    rcases List.mem_append.mp hx with h | h
    · exact ⟨l, hl, h⟩
    · exact ih ht h

theorem joins_cover {α : Type} (f : α → Finset E) (menu : List (List E))
    {A : Finset α} {b : ℕ} (hb : A.card ≤ b)
    (hs : ∀ a ∈ A, ∃ l ∈ menu, l.toFinset = f a) :
    ∃ u ∈ joins menu b, u.toFinset = A.biUnion f := by
  classical
  induction A using Finset.induction_on generalizing b with
  | empty =>
    have hn : [] ∈ joins menu b := by
      induction b with
      | zero => simp [joins]
      | succ b ih => exact List.mem_append_left _ (ih (Nat.zero_le _))
    exact ⟨[], hn, by simp⟩
  | @insert a A hn ih =>
    rw [Finset.card_insert_of_notMem hn] at hb
    cases b with
    | zero => omega
    | succ b =>
      obtain ⟨l, hl, eq⟩ := hs a (Finset.mem_insert_self ..)
      obtain ⟨t, ht, et⟩ := ih (Nat.le_of_succ_le_succ hb)
        (fun i hi => hs i (Finset.mem_insert_of_mem hi))
      refine ⟨l ++ t, ?_, by rw [List.toFinset_append, eq, et, Finset.biUnion_insert]⟩
      rw [joins]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, List.mem_map_of_mem ht⟩)

theorem joins_remove {old : List E} {D : Finset E} {b : ℕ}
    (hs : D ⊆ old.toFinset) (hb : D.card ≤ b) :
    ∃ d ∈ joins (old.map fun j => [j]) b, d.toFinset = D := by
  have eq : D.biUnion (fun j => {j}) = D := by ext; simp
  obtain ⟨d, hd, de⟩ := joins_cover (fun j => {j}) (old.map fun j => [j]) hb
    (fun j hj => ⟨[j], List.mem_map_of_mem (List.mem_toFinset.mp (hs hj)), by simp⟩)
  exact ⟨d, hd, de.trans eq⟩

/-- A check of the bridge definition of acyclicity followed by an
endpoint test and a connectivity test on the declared vertex set. -/
def treeTest (G : Network V E) (T : Finset V) (l : List E) : Bool :=
  let m := Kruskal.mergers G l
  l.all (fun e =>
    let m' := Kruskal.mergers G (l.filter fun i => decide (i ≠ e))
    decide (Kruskal.label m' (G.ends e).1 ≠ Kruskal.label m' (G.ends e).2)) &&
    decide (nodes G l.toFinset ⊆ T ∧
      ∀ x ∈ T, ∀ y ∈ T, Kruskal.label m x = Kruskal.label m y)

theorem treeTest_iff (G : Network V E) (T : Finset V) (l : List E) :
    treeTest G T l = true ↔ Tree G T l.toFinset := by
  simp only [treeTest, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ne_eq,
    Kruskal.label_eq, List.toFinset_filter, Finset.filter_ne', Tree, Physical.Forest,
    List.mem_toFinset, spans]

/-- Finite exchange data. The graph is over witness IDs E. The edge
supports used for charging are over W. -/
structure Data (V E W : Type) where
  G : Network V E
  T : Finset V
  R : Finset E
  p : ℕ
  menu : List (List E)
  pool : Finset W
  price : W → ℚ
  paths : E → Finset W
  fee : E → ℚ

def install (old i d : List E) : List E :=
  ((old.filter fun j => decide (j ∉ d)) ++ i).dedup

theorem install_set (old i d : List E) :
    (install old i d).toFinset = (old.toFinset \ d.toFinset) ∪ i.toFinset := by
  simp only [install, List.toFinset_dedup, List.toFinset_append, List.toFinset_filter,
    decide_eq_true_eq, Finset.sdiff_eq_filter, List.mem_toFinset]

variable (m : Data V E W)

def raw (old : List E) : List (List E) :=
  let dels := joins (old.map fun j => [j]) (m.p * (m.p + 1))
  (joins m.menu (m.p + 1)).flatMap fun i => dels.map (install old i)

def valid (q n : ℕ) (l : List E) :=
  Tree m.G m.T l.toFinset ∧ red m.R l.toFinset = q ∧ l.toFinset.card = n

def proposals (old : List E) : List (List E) :=
  (raw m old).filter fun l => treeTest m.G m.T l &&
    decide (red m.R l.toFinset = red m.R old.toFinset ∧ l.toFinset.card = old.toFinset.card)

omit [DecidableEq W] in
theorem mem_proposals {old l : List E} :
    l ∈ proposals m old ↔ l ∈ raw m old ∧
      valid m (red m.R old.toFinset) old.toFinset.card l := by
  simp only [proposals, List.mem_filter, Bool.and_eq_true, treeTest_iff, decide_eq_true_eq, valid]

omit [DecidableEq V] [DecidableEq W] in
theorem raw_count (old : List E) : (raw m old).length =
    (m.menu.length + 1) ^ (m.p + 1) * (old.length + 1) ^ (m.p * (m.p + 1)) := by
  simp only [raw, List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate, smul_eq_mul, joins_length]

omit [DecidableEq V] [DecidableEq W] in
theorem raw_subset {old l : List E} (hl : l ∈ raw m old) {j : E} (hj : j ∈ l) :
    j ∈ old ∨ ∃ c ∈ m.menu, j ∈ c := by
  obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hl
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hm
  have hmem := List.mem_toFinset.mpr hj
  rw [install_set] at hmem
  rcases Finset.mem_union.mp hmem with ho | hn
  · exact Or.inl (List.mem_toFinset.mp (Finset.mem_sdiff.mp ho).1)
  · exact Or.inr (joins_source hi (List.mem_toFinset.mp hn))

def offered (P : Finset (Finset E)) : Prop := ∀ C ∈ P, ∃ c ∈ m.menu, c.toFinset = C

variable {old : List E} {o : V} {Y : Finset E} {P : Finset (Finset E)}
    {S : Finset (Finset (Finset E) × Finset E)}

omit [DecidableEq W] in
/-- No exchange supplied by the partition is lost in validation. -/
theorem complete (z : Instance m.G m.T o m.R old.toFinset Y m.p P)
    (s : Grouping m.G m.T m.R old.toFinset m.p P S) (hm : offered m P)
    {a : Finset (Finset E) × Finset E} (ha : a ∈ S) :
    ∃ l ∈ proposals m old, l.toFinset = (old.toFinset \ a.2) ∪ edgeUnion a.1 := by
  obtain ⟨i, hi, ei⟩ := joins_cover id m.menu (s.few a ha)
    (fun C hc => hm C (s.blockSubset ha hc))
  obtain ⟨d, hd, ed⟩ := joins_remove (s.oldSubset ha) (s.exchange_bound z.pieces ha)
  have eq : (install old i d).toFinset = (old.toFinset \ a.2) ∪ edgeUnion a.1 := by
    rw [install_set, ei, ed]
    rfl
  refine ⟨install old i d, (mem_proposals m).mpr ⟨?_, ?_⟩, eq⟩
  · exact List.mem_flatMap.mpr ⟨i, hi, List.mem_map_of_mem hd⟩
  · unfold valid
    rw [eq]
    refine ⟨s.forward a ha, s.preserves_red z ha, ?_⟩
    rw [Finset.card_union_of_disjoint
      (z.apart.mono Finset.sdiff_subset (s.newSubset z.pieces ha)), ← s.size a ha]
    exact Finset.card_sdiff_add_card_eq_card (s.oldSubset ha)

/-- Actual rational potential, including the full fee of each live ID. -/
def score (l : List E) : ℚ :=
  (∑ e ∈ m.pool, m.price e * Move.harmonic (Ledger.users m.paths l.toFinset e).card) +
    ∑ j ∈ l.toFinset, m.fee j

/-- Bill the used supports only once. Distinct IDs naming one site can
still pay separate opening charges; this is an upper bound for decoding. -/
def paid (l : List E) : ℚ :=
  (∑ e ∈ m.pool, if (Ledger.users m.paths l.toFinset e).Nonempty then m.price e else 0) +
    ∑ j ∈ l.toFinset, m.fee j

noncomputable def energy (U : Finset E) : ℝ :=
  Ledger.energy m.pool (fun e => (m.price e : ℝ)) m.paths (fun j => (m.fee j : ℝ)) U

noncomputable def bill (U : Finset E) : ℝ :=
  Ledger.bill m.pool (fun e => (m.price e : ℝ)) m.paths (fun j => (m.fee j : ℝ)) U

omit [DecidableEq V] in
theorem score_cast (l : List E) : (score m l : ℝ) = energy m l.toFinset := by
  simp only [score, energy, Ledger.energy, potential, Rat.cast_add, Rat.cast_sum, Rat.cast_mul,
    Move.harmonic_cast]

omit [DecidableEq V] in
theorem paid_cast (l : List E) : (paid m l : ℝ) = bill m l.toFinset := by
  simp only [paid, bill, Ledger.bill, billed, Rat.cast_add, Rat.cast_sum, apply_ite Rat.cast,
    Rat.cast_zero]

/-- Stable rational minimization. The seed is the null move. -/
def step (l : List E) : List E := Best.choose (score m) l (proposals m l)

theorem step_cases (old : List E) : step m old = old ∨ step m old ∈ proposals m old :=
  (Best.choose_spec (score m) old (proposals m old)).1

theorem step_valid {q n : ℕ} (hz : valid m q n old) : valid m q n (step m old) := by
  rcases step_cases m old with h | h
  · rwa [h]
  · have hl := ((mem_proposals m).mp h).2
    rw [hz.2.1, hz.2.2] at hl
    exact hl

theorem step_subset {j : E} (hj : j ∈ step m old) : j ∈ old ∨ ∃ c ∈ m.menu, j ∈ c := by
  rcases step_cases m old with h | h
  · exact Or.inl (h ▸ hj)
  · exact raw_subset m ((mem_proposals m).mp h).1 hj

theorem step_nodup (hc : old.Nodup) : (step m old).Nodup := by
  rcases step_cases m old with h | h
  · rwa [h]
  · have hr := ((mem_proposals m).mp h).1
    obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨d, _, he⟩ := List.mem_map.mp hm
    rw [← he]
    exact List.nodup_dedup _

theorem step_le (old : List E) : energy m (step m old).toFinset ≤ energy m old.toFinset := by
  rw [← score_cast, ← score_cast]
  exact Rat.cast_le.mpr (Best.choose_spec (score m) old (proposals m old)).2.1

theorem step_le_proposal {l : List E} (hl : l ∈ proposals m old) :
    energy m (step m old).toFinset ≤ energy m l.toFinset := by
  rw [← score_cast, ← score_cast]
  exact Rat.cast_le.mpr ((Best.choose_spec (score m) old (proposals m old)).2.2 _ hl)

/-- The actual chosen step satisfies the averaging inequality for any
admissible comparison partition, with no local optimality assumption. -/
theorem step_gain (hp : ∀ e ∈ m.pool, 0 ≤ m.price e)
    (z : Instance m.G m.T o m.R old.toFinset Y m.p P)
    (s : Grouping m.G m.T m.R old.toFinset m.p P S) (hm : offered m P) :
    bill m old.toFinset - (∑ C ∈ P, energy m C) ≤
      (old.toFinset.card : ℝ) * (energy m old.toFinset - energy m (step m old).toFinset) := by
  refine Ledger.gain _ _ _ _ (fun e he => Rat.cast_nonneg.mpr (hp e he)) s z _
    (sub_nonneg.mpr (step_le m old)) ?_
  intro i hi
  obtain ⟨l, hl, eq⟩ := complete m z s hm hi
  exact sub_le_sub_left (eq ▸ step_le_proposal m hl) _

end KSum.Balanced.Search

/-!
# Iterating the actual search

The incumbent is chosen by the rational bill and the next state by
the rational potential. The comparison witnesses occur only in proofs.
-/

namespace KSum.Balanced.Search

variable {V E W : Type} [DecidableEq V] [DecidableEq E] [DecidableEq W]
variable (m : Data V E W) (seed : List E)

/-- The first projection is the current state. The second is the least
bill seen so far, keeping the earlier state on a tie. -/
def loop : ℕ → List E × List E
  | 0 => (seed, seed)
  | i+1 =>
    let z := loop i
    let l := step m z.1
    (l, if paid m l < paid m z.2 then l else z.2)

def run (h n : ℕ) := (loop m seed (h*n)).2

theorem current_succ (i : ℕ) : (loop m seed (i+1)).1 = step m (loop m seed i).1 := rfl

/-- Every returned list is an attained state of the trace. -/
theorem incumbent_mem (j : ℕ) : ∃ i ≤ j, (loop m seed j).2 = (loop m seed i).1 := by
  induction j with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ j ih =>
    by_cases h : paid m (step m (loop m seed j).1) < paid m (loop m seed j).2
    · exact ⟨j+1, le_rfl, by simp [loop, h]⟩
    · obtain ⟨i, hi, he⟩ := ih
      exact ⟨i, hi.trans (Nat.le_succ _), by simpa only [loop, ite_eq_right h] using he⟩

theorem incumbent_min {i j : ℕ} (h : i ≤ j) :
    bill m (loop m seed j).2.toFinset ≤ bill m (loop m seed i).1.toFinset := by
  rw [← paid_cast, ← paid_cast, Rat.cast_le]
  induction j with
  | zero =>
    rw [Nat.eq_zero_of_le_zero h]
    exact le_rfl
  | succ j ih =>
    have eq : paid m (loop m seed (j+1)).2 =
        min (paid m (step m (loop m seed j).1)) (paid m (loop m seed j).2) := by
      rw [loop]
      dsimp only
      split
      · exact (min_eq_left (le_of_lt ‹_›)).symm
      · exact (min_eq_right (le_of_not_gt ‹_›)).symm
    rw [eq]
    rcases Nat.eq_or_lt_of_le h with he | hl
    · rw [he, current_succ]
      exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (Nat.le_of_lt_succ hl))

def available : Finset E := seed.toFinset ∪ m.menu.flatten.toFinset

def Admitted (q n : ℕ) (l : List E) : Prop :=
  valid m q n l ∧ l.toFinset ⊆ available m seed

variable {q n h : ℕ} {o : V}

theorem current_admitted (hz : valid m q n seed) (i : ℕ) :
    Admitted m seed q n (loop m seed i).1 := by
  induction i with
  | zero => exact ⟨hz, Finset.subset_union_left⟩
  | succ i ih =>
    rw [current_succ]
    refine ⟨step_valid m ih.1, ?_⟩
    intro j hj
    rcases step_subset m (List.mem_toFinset.mp hj) with ho | hf
    · exact ih.2 (List.mem_toFinset.mpr ho)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatten.mpr hf))

theorem run_admitted (hz : valid m q n seed) (h : ℕ) :
    Admitted m seed q n (run m seed h n) := by
  obtain ⟨i, _, hi⟩ := incumbent_mem m seed (h*n)
  unfold run
  rw [hi]
  exact current_admitted m seed hz i

theorem current_nodup (h : seed.Nodup) (i : ℕ) : (loop m seed i).1.Nodup := by
  induction i with
  | zero => exact h
  | succ i ih => exact step_nodup m ih

theorem run_nodup (hc : seed.Nodup) (h n : ℕ) : (run m seed h n).Nodup := by
  obtain ⟨i, _, hi⟩ := incumbent_mem m seed (h*n)
  unfold run
  rw [hi]
  exact current_nodup m seed hc i

/-- A comparison tree is proof data. It may share endpoints, physical
paths and site names with the seed. -/
structure Comparison (o : V) (q : ℕ) (bound : ℝ)
    (Y : Finset E) (P : Finset (Finset E)) : Prop where
  fresh : Tree m.G m.T Y
  color : red m.R Y = q
  root : atRoot m.G o m.R Y
  pieces : Pieces m.G m.R m.p Y P
  menu : offered m P
  cost : ∑ C ∈ P, energy m C ≤ bound

/-- n+1 disjoint copies in the fixed menu suffice for every stage of a
run, whatever the history of the previous exchanges. -/
def Copies (o : V) (q n : ℕ) (bound : ℝ) : Prop :=
  ∃ Y : Fin (n+1) → Finset E, (Pairwise fun i j => Disjoint (Y i) (Y j)) ∧
    ∀ i, ∃ P, Comparison m o q bound (Y i) P

theorem fresh_copy {bound : ℝ} (hy : Copies m o q n bound) {X : Finset E}
    (hx : X.card = n) :
    ∃ Y P, Disjoint X Y ∧ Comparison m o q bound Y P := by
  obtain ⟨Y, apart, cert⟩ := hy
  by_cases h : ∃ i, Disjoint X (Y i)
  · obtain ⟨i, hi⟩ := h
    obtain ⟨P, hP⟩ := cert i
    exact ⟨Y i, P, hi, hP⟩
  · have every (i : Fin (n+1)) : ∃ x ∈ X, x ∈ Y i :=
      Finset.not_disjoint_iff.mp (fun h' => h ⟨i, h'⟩)
    choose pick memX memY using every
    have inj : Function.Injective pick := by
      intro i j he
      by_contra hn
      exact Finset.disjoint_left.mp (apart hn) (memY i) (he.symm ▸ memY j)
    have count : (Finset.univ : Finset (Fin (n+1))).card ≤ X.card :=
      Finset.card_le_card_of_injOn pick (fun i _ => memX i) inj.injOn
    rw [Finset.card_univ, Fintype.card_fin, hx] at count
    omega

/-- Interface for F2. Universality is over trees on the very same
network. The executable functions above do not take this argument. -/
def ExchangeTheorem (o : V) : Prop :=
  ∀ (X Y : Finset E) (P : Finset (Finset E)), Instance m.G m.T o m.R X Y m.p P →
    ∃ S, Grouping m.G m.T m.R X m.p P S

theorem current_gain {bound : ℝ} (hx : ExchangeTheorem m o)
    (hz : valid m q n seed) (ho : o ∈ m.T) (hr : atRoot m.G o m.R (available m seed))
    (hp : ∀ e ∈ m.pool, 0 ≤ m.price e) (hy : Copies m o q n bound) (i : ℕ) :
    bill m (loop m seed i).1.toFinset - bound ≤ (n : ℝ) *
      (energy m (loop m seed i).1.toFinset - energy m (loop m seed (i+1)).1.toFinset) := by
  obtain ⟨⟨ht, hq, hc⟩, hsub⟩ := current_admitted m seed hz i
  obtain ⟨Y, P, apart, cy⟩ := fresh_copy m hy hc
  have z : Instance m.G m.T o m.R (loop m seed i).1.toFinset Y m.p P :=
    ⟨ho, ht, cy.fresh, apart, hq.trans cy.color.symm,
     fun e he => hr e (Finset.inter_subset_inter_right hsub he), cy.root, cy.pieces⟩
  obtain ⟨S, s⟩ := hx _ _ _ z
  have gain := step_gain m hp z s cy.menu
  rw [hc] at gain
  rw [current_succ]
  exact (sub_le_sub_left cy.cost _).trans gain

/-- A branch of the concrete search. Besides F2, it requires a valid
seed, a comparison menu and the lower bound from feasible decoding.
No premise refers to the algorithm's gains or to a terminal state. -/
theorem guarantee {C F ε : ℝ} (hx : ExchangeTheorem m o)
    (hz : valid m q n seed) (ho : o ∈ m.T) (hr : atRoot m.G o m.R (available m seed))
    (hp : ∀ e ∈ m.pool, 0 ≤ m.price e)
    (hy : Copies m o q n (Real.log 4 * (1 + 1 / (h : ℝ)) * C + F))
    (hh : 0 < h) (hn : 0 < n) (hc : 0 ≤ C) (he : 8 ≤ (h : ℝ) * ε)
    (start : energy m seed.toFinset ≤ 2 * C + F)
    (lower : ∀ l, Admitted m seed q n l → C + F ≤ bill m l.toFinset) :
    Admitted m seed q n (run m seed h n) ∧
      bill m (run m seed h n).toFinset ≤ (Real.log 4 + ε) * C + F := by
  have last : C + F ≤ energy m (loop m seed (h*n)).1.toFinset :=
    (lower _ (current_admitted m seed hz _)).trans
      (Ledger.bill_le _ _ _ _ (fun e he => Rat.cast_nonneg.mpr (hp e he)) _)
  obtain ⟨i, hi, hcost⟩ := Descent.guarantee hh hn hc he
    (fun i => energy m (loop m seed i).1.toFinset) (fun i => bill m (loop m seed i).1.toFinset)
    start last (fun i _ => current_gain m seed hx hz ho hr hp hy i)
  exact ⟨run_admitted m seed hz h, (incumbent_min m seed hi.le).trans hcost⟩

end KSum.Balanced.Search

/-!
# Copying and removing ID tags

A menu can be duplicated once, before the search, by adjoining a tag
from 0 through n to each witness ID. No tree can contain two tags of
the same original ID. Thus erasing tags preserves the budget, every
support load, every fee and the exact size of the tree.
-/

namespace KSum.Balanced.Search
open Physical

variable {V E W : Type} {n : ℕ}

/-- Use n+1 fixed colors on an n-edge tree. -/
abbrev Marked (E : Type) (n : ℕ) := E × Fin (n+1)

def tag (i : Fin (n+1)) (j : E) : Marked E n := (j, i)

def copies (m : Data V E W) (n : ℕ) : Data V (Marked E n) W where
  G := ⟨fun j => m.G.ends j.1⟩
  T := m.T
  R := m.R ×ˢ Finset.univ
  p := m.p
  menu := (List.finRange (n+1)).flatMap fun i => m.menu.map (fun c => c.map (tag i))
  pool := m.pool
  price := m.price
  paths := fun j => m.paths j.1
  fee := fun j => m.fee j.1

theorem copies_length (m : Data V E W) (n : ℕ) :
    (copies m n).menu.length = (n+1) * m.menu.length := by
  simp only [copies, List.length_flatMap, List.length_map, List.map_const',
    List.length_finRange, List.sum_replicate, smul_eq_mul]

theorem tag_inj (i : Fin (n+1)) : Function.Injective (tag (E := E) i) :=
  fun _ _ h => congrArg Prod.fst h

variable [DecidableEq E] (m : Data V E W) {U : Finset (Marked E n)}

theorem map_set {α β : Type} [DecidableEq α] [DecidableEq β] (l : List α) (f : α → β) :
    (l.map f).toFinset = l.toFinset.image f := by
  ext x
  simp

@[simp] theorem untag (i : Fin (n+1)) (Y : Finset E) :
    (Y.image (tag i)).image Prod.fst = Y := by
  rw [Finset.image_image]
  exact Finset.image_id

theorem tag_unique (i : Fin (n+1)) (Y : Finset E) :
    Set.InjOn Prod.fst (↑(Y.image (tag i)) : Set (Marked E n)) := by
  rw [← Finset.card_image_iff, untag, Finset.card_image_of_injective _ (tag_inj i)]

theorem tags_apart (Y : Finset E) :
    Pairwise fun i j : Fin (n+1) => Disjoint (Y.image (tag i)) (Y.image (tag j)) := by
  intro i j ne
  refine Finset.disjoint_left.mpr ?_
  intro a hi hj
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨y, _, eq⟩ := Finset.mem_image.mp hj
  exact ne (congrArg Prod.snd eq.symm)

private theorem edge {α β : Type} [DecidableEq β] (G : Network α β) {A : Finset β}
    {j : β} (hj : j ∈ A) : Reach G A (G.ends j).1 (G.ends j).2 :=
  .tail .refl ⟨j, by simp [active, hj], Or.inl (Prod.eta _)⟩

theorem forget_reach {x y : V} :
    Reach (copies m n).G U x y ↔ Reach m.G (U.image Prod.fst) x y := by
  constructor
  · refine lift_witness_reach m.G (copies m n).G ?_
    intro j hj
    exact edge m.G (Finset.mem_image_of_mem Prod.fst hj)
  · refine lift_witness_reach _ _ ?_
    intro j hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
    exact edge (copies m n).G ha

theorem forest_unique (h : Forest (copies m n).G U) :
    Set.InjOn Prod.fst (U : Set (Marked E n)) := by
  intro a ha b hb eq
  by_contra hn
  apply h a ha
  have he : (copies m n).G.ends a = (copies m n).G.ends b := congrArg m.G.ends eq
  rw [he]
  exact edge _ (Finset.mem_erase.mpr ⟨Ne.symm hn, hb⟩)

theorem erase_project (hu : Set.InjOn Prod.fst (U : Set (Marked E n)))
    {a : Marked E n} (ha : a ∈ U) :
    (U.erase a).image Prod.fst = (U.image Prod.fst).erase a.1 := by
  ext x
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hb
    exact Finset.mem_erase.mpr
      ⟨fun eq => hn (hu hm ha eq), Finset.mem_image_of_mem Prod.fst hm⟩
  · intro h
    obtain ⟨hn, hm⟩ := Finset.mem_erase.mp h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
      ⟨fun eq => hn (congrArg Prod.fst eq), hb⟩)

theorem forget_forest (hu : Set.InjOn Prod.fst (U : Set (Marked E n))) :
    Forest (copies m n).G U ↔ Forest m.G (U.image Prod.fst) := by
  constructor
  · intro h j hj conn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
    apply h a ha
    rw [forget_reach, erase_project hu ha]
    exact conn
  · intro h a ha conn
    rw [forget_reach, erase_project hu ha] at conn
    exact h _ (Finset.mem_image_of_mem Prod.fst ha) conn

theorem forget_red (hu : Set.InjOn Prod.fst (U : Set (Marked E n))) :
    red (copies m n).R U = red m.R (U.image Prod.fst) := by
  have eq : (U.image Prod.fst) ∩ m.R = (U ∩ (copies m n).R).image Prod.fst := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, copies, Finset.mem_product, Finset.mem_univ,
      and_true]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hr⟩
      exact ⟨a, ⟨ha, hr⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hr⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hr⟩
  unfold red
  rw [eq, Finset.card_image_iff.mpr
    (hu.mono (Finset.coe_subset.mpr Finset.inter_subset_left))]

theorem forget_root {o : V} (hr : atRoot m.G o m.R (U.image Prod.fst)) :
    atRoot (copies m n).G o (copies m n).R U := by
  intro j hj
  obtain ⟨hm, hc⟩ := Finset.mem_inter.mp hj
  exact hr j.1 (Finset.mem_inter.mpr
    ⟨Finset.mem_image_of_mem _ hm, (Finset.mem_product.mp hc).1⟩)

section Vertices

variable [DecidableEq V]

theorem forget_nodes : nodes (copies m n).G U = nodes m.G (U.image Prod.fst) := by
  unfold nodes
  rw [Finset.image_biUnion]
  rfl

theorem forget_tree (hu : Set.InjOn Prod.fst (U : Set (Marked E n))) :
    Tree (copies m n).G m.T U ↔ Tree m.G m.T (U.image Prod.fst) := by
  simp only [Tree, forget_nodes, forget_forest m hu, spans, forget_reach]

theorem forget_block : block (copies m n).G U ↔ block m.G (U.image Prod.fst) := by
  simp only [block, forget_nodes, spans, forget_reach]

theorem forget_valid {q : ℕ} {l : List (Marked E n)}
    (hv : valid (copies m n) q n l) : valid m q n (l.map Prod.fst) := by
  have hu := forest_unique m hv.1.1
  unfold valid
  rw [map_set, ← forget_tree m hu, ← forget_red m hu, Finset.card_image_iff.mpr hu]
  exact hv

theorem tag_valid {q : ℕ} {l : List E} (hv : valid m q n l) (i : Fin (n+1)) :
    valid (copies m n) q n (l.map (tag i)) := by
  have hu := tag_unique i l.toFinset
  change Tree (copies m n).G m.T _ ∧ _ ∧ _
  rw [map_set, forget_tree m hu, forget_red m hu, untag,
    Finset.card_image_of_injective _ (tag_inj i)]
  exact hv

end Vertices

/-- All IDs usable by the duplicated search come from the given menu or
the seed. No tagged copy enlarges the projected support. -/
theorem forget_available (seed : List E) (i : Fin (n+1)) :
    (available (copies m n) (seed.map (tag i))).image Prod.fst ⊆ available m seed := by
  intro j hj
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
  rcases Finset.mem_union.mp ha with h | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
  · obtain ⟨c, hc, hca⟩ := List.mem_flatten.mp (List.mem_toFinset.mp h)
    obtain ⟨k, _, hm⟩ := List.mem_flatMap.mp hc
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hca
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨l, hl, hx⟩))

theorem tag_root {o : V} {seed : List E} (hr : atRoot m.G o m.R (available m seed))
    (i : Fin (n+1)) :
    atRoot (copies m n).G o (copies m n).R (available (copies m n) (seed.map (tag i))) :=
  forget_root m fun e he => hr e (Finset.inter_subset_inter_right (forget_available m seed i) he)

theorem forget_admitted [DecidableEq V] {q : ℕ} {seed : List E}
    {i : Fin (n+1)} {l : List (Marked E n)}
    (hd : Admitted (copies m n) (seed.map (tag i)) q n l) :
    Admitted m seed q n (l.map Prod.fst) := by
  refine ⟨forget_valid m hd.1, ?_⟩
  rw [map_set]
  exact (Finset.image_mono Prod.fst hd.2).trans (forget_available m seed i)

theorem tag_offered {P : Finset (Finset E)} (hs : offered m P) (i : Fin (n+1)) :
    offered (copies m n) (P.image (Finset.image (tag i))) := by
  intro C hc
  obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨l, hl, rfl⟩ := hs B hb
  exact ⟨_, List.mem_flatMap.mpr
    ⟨i, List.mem_finRange _, List.mem_map_of_mem hl⟩, map_set _ _⟩

theorem tag_pieces [DecidableEq V] {P : Finset (Finset E)} {Y : Finset E}
    (hp : Pieces m.G m.R m.p Y P) (i : Fin (n+1)) :
    Pieces (copies m n).G (copies m n).R m.p (Y.image (tag i))
      (P.image (Finset.image (tag i))) := by
  constructor
  · rw [← hp.cover]
    unfold edgeUnion
    rw [Finset.image_biUnion, Finset.biUnion_image]
    rfl
  · intro A ha B hb ne
    obtain ⟨C, hc, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨D, hd, rfl⟩ := Finset.mem_image.mp hb
    have sep := hp.disjoint hc hd (fun eq => ne (congrArg (Finset.image (tag i)) eq))
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨f, hf, eq⟩ := Finset.mem_image.mp hy
    exact Finset.disjoint_left.mp sep he ((tag_inj i eq) ▸ hf)
  · intro C hc
    obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp hc
    exact (hp.nonempty B hb).image _
  · intro C hc
    obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp hc
    rw [forget_block, untag]
    exact hp.connected B hb
  · intro C hc
    obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.card_image_of_injective _ (tag_inj i)]
    exact hp.size B hb
  · intro C hc
    obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp hc
    rw [forget_red m (tag_unique i B), untag]
    exact hp.color B hb

variable [DecidableEq W]

theorem users_image (e : W) : Ledger.users m.paths (U.image Prod.fst) e =
    (Ledger.users (copies m n).paths U e).image Prod.fst := by
  unfold Ledger.users
  rw [Finset.filter_image]
  rfl

theorem forget_energy (hu : Set.InjOn Prod.fst (U : Set (Marked E n))) :
    energy (copies m n) U = energy m (U.image Prod.fst) := by
  unfold energy Ledger.energy potential
  rw [Finset.sum_image hu]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  have hs : Ledger.users (copies m n).paths U e ⊆ U := Finset.filter_subset _ _
  rw [users_image m e, Finset.card_image_iff.mpr (hu.mono (Finset.coe_subset.mpr hs))]
  rfl

theorem forget_bill (hu : Set.InjOn Prod.fst (U : Set (Marked E n))) :
    bill (copies m n) U = bill m (U.image Prod.fst) := by
  unfold bill Ledger.bill billed
  rw [Finset.sum_image hu]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  simp only [users_image m e, Finset.image_nonempty]
  rfl

theorem tag_energy (i : Fin (n+1)) (Y : Finset E) :
    energy (copies m n) (Y.image (tag i)) = energy m Y := by
  rw [forget_energy m (tag_unique i Y), untag]

variable [DecidableEq V] {o : V} {q : ℕ} {bound : ℝ}
  {Y : Finset E} {P : Finset (Finset E)}

theorem tag_comparison (hc : Comparison m o q bound Y P) (i : Fin (n+1)) :
    Comparison (copies m n) o q bound (Y.image (tag i))
      (P.image (Finset.image (tag i))) := by
  refine ⟨?_, ?_, ?_, tag_pieces m hc.pieces i, tag_offered m hc.menu i, ?_⟩
  · change Tree (copies m n).G m.T _
    rw [forget_tree m (tag_unique i Y), untag]
    exact hc.fresh
  · rw [forget_red m (tag_unique i Y), untag]
    exact hc.color
  · apply forget_root m
    rw [untag]
    exact hc.root
  · rw [Finset.sum_image (Finset.image_injective (tag_inj i)).injOn]
    simp only [tag_energy]
    exact hc.cost

theorem enough_copies (hc : Comparison m o q bound Y P) (n : ℕ) :
    Copies (copies m n) o q n bound :=
  ⟨fun i => Y.image (tag i), tags_apart Y, fun i => ⟨_, tag_comparison m hc i⟩⟩

/-- A complete branch search on the original labels. Copies are an
internal device, created before the first step and removed from the result. -/
def runCopied (seed : List E) (h n : ℕ) : List E :=
  (run (copies m n) (seed.map (tag (0 : Fin (n+1)))) h n).map Prod.fst

theorem runCopied_admitted {seed : List E} (hz : valid m q n seed) (h : ℕ) :
    Admitted m seed q n (runCopied m seed h n) :=
  forget_admitted m (run_admitted _ _ (tag_valid m hz 0) h)

theorem runCopied_nodup {seed : List E} (hz : valid m q n seed) (hn : seed.Nodup) (h : ℕ) :
    (runCopied m seed h n).Nodup := by
  let i : Fin (n+1) := 0
  have ht := run_admitted (copies m n) _ (tag_valid m hz i) h
  have inj := forest_unique m ht.1.1.1
  exact List.Nodup.map_on (fun _ ha _ hb => inj
    (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb))
    (run_nodup _ _ (hn.map (tag_inj i)) h n)

/-- Exact count of the unfiltered list of alternatives at each step.
This counts proposals only, not the bit cost of scoring or validation. -/
theorem copied_raw_count {seed : List E} (hz : valid m q n seed) (hn : seed.Nodup) (t : ℕ) :
    let c := copies m n
    let current := (loop c (seed.map (tag (0 : Fin (n+1)))) t).1
    (raw c current).length =
      ((n+1) * m.menu.length + 1) ^ (m.p + 1) * (n+1) ^ (m.p * (m.p + 1)) := by
  let i : Fin (n+1) := 0
  have hc := (current_admitted (copies m n) _ (tag_valid m hz i) t).1.2.2
  rw [List.toFinset_card_of_nodup (current_nodup _ _ (hn.map (tag_inj i)) t)] at hc
  dsimp only
  rw [raw_count, copies_length, hc]
  rfl

/-- Only a single comparison tree on the original ID type is needed.
It need not be disjoint from the initial tree or any intermediate tree.
The branch returns a tree of the exact red budget and a cost guarantee
for its projected witness IDs, with the full fee term unscaled. -/
theorem runCopied_guarantee {seed : List E} {h : ℕ} {C F ε : ℝ}
    (hx : ExchangeTheorem (copies m n) o)
    (hz : valid m q n seed) (ho : o ∈ m.T) (hr : atRoot m.G o m.R (available m seed))
    (hp : ∀ e ∈ m.pool, 0 ≤ m.price e)
    (hy : Comparison m o q (Real.log 4 * (1 + 1 / (h : ℝ)) * C + F) Y P)
    (hh : 0 < h) (hn : 0 < n) (hc : 0 ≤ C) (he : 8 ≤ (h : ℝ) * ε)
    (start : energy m seed.toFinset ≤ 2 * C + F)
    (lower : ∀ l, Admitted m seed q n l → C + F ≤ bill m l.toFinset) :
    Admitted m seed q n (runCopied m seed h n) ∧
      bill m (runCopied m seed h n).toFinset ≤ (Real.log 4 + ε) * C + F := by
  let i : Fin (n+1) := 0
  have start' : energy (copies m n) (seed.map (tag i)).toFinset ≤ 2 * C + F := by
    rw [map_set, tag_energy]
    exact start
  have lower' (l : List (Marked E n)) (hl : Admitted (copies m n) (seed.map (tag i)) q n l) :
      C + F ≤ bill (copies m n) l.toFinset := by
    have bnd := lower _ (forget_admitted m hl)
    rw [map_set, ← forget_bill m (forest_unique m hl.1.1.1)] at bnd
    exact bnd
  obtain ⟨hv, hb⟩ := guarantee (copies m n) _ hx (tag_valid m hz i) ho (tag_root m hr i)
    hp (enough_copies m hy n) hh hn hc he start' lower'
  refine ⟨forget_admitted m hv, ?_⟩
  unfold runCopied
  rw [map_set]
  rw [forget_bill m (forest_unique m hv.1.1.1)] at hb
  exact hb

end KSum.Balanced.Search
