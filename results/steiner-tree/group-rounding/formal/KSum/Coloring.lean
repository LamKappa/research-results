import KSum.Routing

/-! An elementary perfect hash family for the simultaneous color rows in K1.
    A slope sends x to the bin containing its multiple on an integer circle.
    The circle has one bin of width U+1 per color. No prime search is needed.
    The executable family is independent of the target set. -/

namespace KSum.PerfectHash

def colors (a : ℕ) : ℕ := 6 * a ^ 2 + 1

def period (U a : ℕ) : ℕ := colors a * (U + 1)

def color (U a slope : ℕ) (x : Fin U) : Fin (colors a) :=
  ⟨(slope * x.val % period U a) / (U + 1), by
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos U)).mpr
    exact Nat.mod_lt _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos U))⟩

/-- For a small universe the identity suffices. Otherwise enumerate all
    slopes, including zero, with no primality or coprimality tests. -/
def family (U a : ℕ) : List (Fin U → Fin (colors a)) :=
  if h : U ≤ colors a then [fun x => ⟨x.val, lt_of_lt_of_le x.isLt h⟩]
  else (List.range (period U a)).map (color U a)

theorem family_size (U a : ℕ) : (family U a).length ≤ (U + 1) ^ 2 := by
  unfold family
  split
  · simp only [List.length_singleton]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · rename_i h
    rw [List.length_map, List.length_range, period, pow_two]
    exact Nat.mul_le_mul_right (U + 1) (by omega)

/-- An upper bound on products computed by a nontrivial family. -/
theorem product_bound {U a slope : ℕ} (hu : colors a < U) (hs : slope < period U a)
    (x : Fin U) : slope * x.val < (U + 1) ^ 3 := by
  have ht : slope < (U + 1) ^ 2 := by
    apply hs.trans_le
    rw [period, pow_two]
    exact Nat.mul_le_mul_right (U + 1) (by omega)
  rw [show (U + 1) ^ 3 = (U + 1) ^ 2 * (U + 1) by ring]
  exact (Nat.mul_le_mul_left slope (by omega : x.val ≤ U + 1)).trans_lt
    (Nat.mul_lt_mul_of_pos_right ht (Nat.succ_pos U))

private theorem common_bin {w r s : ℕ} (hw : 0 < w) (h : r / w = s / w) :
    r < s + w ∧ s < r + w := by
  have hr := Nat.mod_add_div r w
  rw [h] at hr
  have hs := Nat.mod_add_div s w
  have hr' := Nat.mod_lt r hw
  have hs' := Nat.mod_lt s hw
  omega

/-- For x ≥ y with difference d, a collision places the shifted multiple
    slope*d + w in the first two bins modulo Q. -/
private theorem collision {x y d Q w slope : ℕ} (hw : 0 < w) (hd : d + y = x)
    (he : (slope * x % Q) / w = (slope * y % Q) / w) :
    (slope * d + w) % Q < 2 * w := by
  obtain ⟨hlt, hgt⟩ := common_bin hw he
  have hmod : slope * d + w ≡ slope * x % Q + w - slope * y % Q [MOD Q] := by
    apply Nat.ModEq.add_right_cancel (Nat.mod_modEq (slope * y) Q).symm
    rw [Nat.sub_add_cancel hgt.le]
    rw [show slope * d + w + slope * y = slope * x + w by rw [← hd]; ring]
    exact (Nat.mod_modEq (slope * x) Q).symm.add_right w
  exact (show (slope * d + w) % Q = _ from hmod).trans_lt
    ((Nat.mod_le _ Q).trans_lt (by omega))

private def bad (Q w d : ℕ) : Finset ℕ :=
  (Finset.range Q).filter (fun s => (s * d + w) % Q < 2 * w)

private def box (Q w d s : ℕ) : ℕ × ℕ :=
  ((s * d + w) / Q, (s * d + w) % Q / d)

/-- The first coordinate fixes the number of wraps. Within each wrap,
    different slopes have remainders separated by at least d. -/
private theorem box_injective (Q w d : ℕ) (hd : 0 < d) : Function.Injective (box Q w d) := by
  intro s t he
  have h₁ : (s * d + w) / Q = (t * d + w) / Q := congrArg Prod.fst he
  have h₂ : (s * d + w) % Q / d = (t * d + w) % Q / d := congrArg Prod.snd he
  obtain ⟨hl, hr⟩ := common_bin hd h₂
  have hs := Nat.mod_add_div (s * d + w) Q
  rw [h₁] at hs
  have ht := Nat.mod_add_div (t * d + w) Q
  rcases lt_trichotomy s t with h | h | h
  · have hm := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hm
    omega
  · exact h
  · have hm := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hm
    omega

private theorem bad_count (Q w d : ℕ) (hd : 0 < d) (hdw : d ≤ w) (hw : w ≤ Q) :
    (bad Q w d).card ≤ 6 * w := by
  let boxes := Finset.range (d + 1) ×ˢ Finset.range (2 * w / d + 1)
  have hmap : Set.MapsTo (box Q w d) (bad Q w d : Set ℕ) (boxes : Set (ℕ × ℕ)) := by
    intro s hs
    obtain ⟨hs', hlt⟩ := Finset.mem_filter.mp hs
    have hsq := Finset.mem_range.mp hs'
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · change (s * d + w) / Q < d + 1
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < Q)).mpr
      have hm := Nat.mul_lt_mul_of_pos_right hsq hd
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d Q]
      omega
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)
  calc
    _ ≤ boxes.card :=
      Finset.card_le_card_of_injOn (box Q w d) hmap (box_injective Q w d hd).injOn
    _ = (d + 1) * (2 * w / d + 1) := by simp [boxes]
    _ ≤ (2 * d) * (2 * w / d + 1) := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (d * (2 * w / d) + d) := by ring
    _ ≤ _ := by
      have hmul := Nat.mul_div_le (2 * w) d
      omega

private def excluded (U a : ℕ) (z : Fin U × Fin U) : Finset ℕ :=
  if z.2.val < z.1.val then bad (period U a) (U + 1) (z.1.val - z.2.val) else ∅

private theorem excluded_count (U a : ℕ) (z : Fin U × Fin U) :
    (excluded U a z).card ≤ 6 * (U + 1) := by
  unfold excluded
  split
  · apply bad_count
    · omega
    · omega
    · rw [period, colors, Nat.add_mul, Nat.one_mul]
      omega
  · simp

private theorem good_slope (U a : ℕ) (S : Finset (Fin U)) (hS : S.card ≤ a) :
    ∃ s < period U a, Set.InjOn (color U a s) (S : Set (Fin U)) := by
  let pool := (S ×ˢ S).biUnion (excluded U a)
  have hc : pool.card < period U a := by
    calc
      _ ≤ ∑ z ∈ S ×ˢ S, (excluded U a z).card := Finset.card_biUnion_le
      _ ≤ (S ×ˢ S).card • (6 * (U + 1)) :=
        Finset.sum_le_card_nsmul _ _ _ (fun z _ => excluded_count U a z)
      _ = S.card * S.card * (6 * (U + 1)) := by rw [Finset.card_product, smul_eq_mul]
      _ ≤ a * a * (6 * (U + 1)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hS hS)
      _ < period U a := by unfold period colors; nlinarith
  obtain ⟨s, hs, hgood⟩ : ∃ s ∈ Finset.range (period U a), s ∉ pool := by
    by_contra! h
    have hle := Finset.card_le_card (show Finset.range (period U a) ⊆ pool from h)
    rw [Finset.card_range] at hle
    omega
  have hsep (x : Fin U) (hx : x ∈ S) (y : Fin U) (hy : y ∈ S)
      (hxy : y.val < x.val) (he : color U a s x = color U a s y) : False := by
    apply hgood
    refine Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩
    simp only [excluded, ite_eq_left hxy]
    apply Finset.mem_filter.mpr
    exact ⟨hs, collision (Nat.succ_pos U) (Nat.sub_add_cancel hxy.le) (congrArg Fin.val he)⟩
  refine ⟨s, Finset.mem_range.mp hs, ?_⟩
  intro x hx y hy he
  rcases lt_trichotomy x.val y.val with h | h | h
  · exact (hsep y hy x hx h he.symm).elim
  · exact Fin.ext h
  · exact (hsep x hx y hy h he).elim

/-- The same finite list works for every set of up to a distinct objects.
    This includes the empty universe and the case a = 0. -/
theorem family_perfect (U a : ℕ) (S : Finset (Fin U)) (hS : S.card ≤ a) :
    ∃ f ∈ family U a, Set.InjOn f (S : Set (Fin U)) := by
  unfold family
  split
  · refine ⟨_, List.mem_singleton_self _, ?_⟩
    intro x _ y _ he
    exact Fin.ext (congrArg (fun z : Fin (colors a) => z.val) he)
  · obtain ⟨s, hs, hi⟩ := good_slope U a S hS
    exact ⟨color U a s, List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩, hi⟩

/-- One map separates the target objects in *all* rows, including a row
    that records terminal identity. The input map numbers row objects. -/
theorem family_simultaneous {ι V : Type*} (U a : ℕ) (rows : Finset ι) (K : Finset V)
    (obj : ι → V → Fin U) (hsize : rows.card * K.card ≤ a) :
    ∃ f ∈ family U a, ∀ i ∈ rows,
      Set.InjOn f (K.image (obj i) : Set (Fin U)) ∧
      (K.image (f ∘ obj i)).card = (K.image (obj i)).card := by
  let S := rows.biUnion (fun i => K.image (obj i))
  have hS : S.card ≤ a := by
    calc
      _ ≤ ∑ i ∈ rows, (K.image (obj i)).card := Finset.card_biUnion_le
      _ ≤ rows.card • K.card := Finset.sum_le_card_nsmul _ _ _ (fun _ _ => Finset.card_image_le)
      _ ≤ _ := by rw [smul_eq_mul]; exact hsize
  obtain ⟨f, hf, hi⟩ := family_perfect U a S hS
  refine ⟨f, hf, ?_⟩
  intro i hrow
  have hr : Set.InjOn f (K.image (obj i) : Set (Fin U)) :=
    hi.mono fun _ hx => Finset.mem_biUnion.mpr ⟨i, hrow, hx⟩
  rw [← Finset.image_image]
  exact ⟨hr, Finset.card_image_of_injOn hr⟩

/-- If a returned assignment matches the target colors, the true count
    of distinct objects in its row is at least the target count.
    Injectivity on the returned assignment is unnecessary. -/
theorem row_transfer {V : Type*} {U c : ℕ} (K L : Finset V)
    (obj : V → Fin U) (f : Fin U → Fin c)
    (hi : Set.InjOn f (K.image obj : Set (Fin U)))
    (hmatch : ∀ x ∈ K, ∃ y ∈ L, f (obj y) = f (obj x)) :
    (K.image obj).card ≤ (L.image obj).card := by
  have hsub : (K.image obj).image f ⊆ (L.image obj).image f := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_subset_iff.mpr fun x hx => Finset.mem_image.mpr (hmatch x hx)
  rw [← Finset.card_image_of_injOn hi]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end KSum.PerfectHash

/-! Bottom-up search for K1. Each leaf has one prescribed color vector.
    A row carries the rational price and an actual placement of the subtree.
    At an internal node the two child tables are computed once. Each possible
    root site then scans each table separately to find a cheapest attachment.
    Neither terminal tuples nor internal site assignments are enumerated. -/

namespace KSum.Table

variable {V E : Type} {C : Type*}

/-- Only leaves carry colors. Internal nodes have no assigned site yet. -/
inductive Pattern (C : Type*) where
  | leaf (c : C)
  | join (l r : Pattern C)

def Pattern.height : Pattern C → ℕ
  | .leaf _ => 0
  | .join l r => max l.height r.height + 1

def Pattern.labels : Pattern C → List C
  | .leaf c => [c]
  | .join l r => l.labels ++ r.labels

def pattern (code : V → C) : BTree V → Pattern C
  | .tip v => .leaf (code v)
  | .fork _ l _ r _ => .join (pattern code l) (pattern code r)

theorem pattern_height (code : V → C) (t : BTree V) :
    (pattern code t).height = t.height := by
  induction t with
  | tip => rfl
  | fork _ _ _ _ _ hl hr => simp only [pattern, Pattern.height, BTree.height, hl, hr]

theorem pattern_labels (code : V → C) (t : BTree V) :
    (pattern code t).labels = t.labels.map code := by
  induction t with
  | tip => rfl
  | fork _ _ _ _ _ hl hr =>
    simp only [pattern, Pattern.labels, BTree.labels, hl, hr, List.map_append]

def patterns (palette : List C) : ℕ → List (Pattern C)
  | 0 => palette.map .leaf
  | h + 1 =>
    let small := patterns palette h
    palette.map .leaf ++ small.flatMap (fun l => small.map (fun r => .join l r))

theorem pattern_mem (palette : List C) (h : ℕ) (code : V → C) (t : BTree V)
    (hh : t.height ≤ h) (hc : ∀ v ∈ t.labels, code v ∈ palette) :
    pattern code t ∈ patterns palette h := by
  induction h generalizing t with
  | zero =>
    cases t with
    | tip v => exact List.mem_map.mpr ⟨code v, hc v List.mem_cons_self, rfl⟩
    | fork => simp [BTree.height] at hh
  | succ h ih =>
    rw [patterns]
    cases t with
    | tip v =>
      exact List.mem_append_left _ (List.mem_map.mpr ⟨code v, hc v List.mem_cons_self, rfl⟩)
    | fork v l a r b =>
      simp only [BTree.height] at hh
      have hl := ih l (by omega) (fun x hx => hc x (List.mem_append_left _ hx))
      have hr := ih r (by omega) (fun x hx => hc x (List.mem_append_right _ hx))
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨pattern code l, hl, List.mem_map.mpr ⟨pattern code r, hr, rfl⟩⟩)

theorem patterns_height {palette : List C} {h : ℕ} {p : Pattern C}
    (hp : p ∈ patterns palette h) : p.height ≤ h := by
  induction h generalizing p with
  | zero =>
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
    exact le_rfl
  | succ h ih =>
    rcases List.mem_append.mp hp with htip | hjoin
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp htip
      exact Nat.zero_le _
    · obtain ⟨l, hl, hright⟩ := List.mem_flatMap.mp hjoin
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hright
      exact Nat.succ_le_succ (max_le (ih hl) (ih hr))

private theorem patterns_step (palette : List C) (h : ℕ) :
    (patterns palette (h + 1)).length =
      palette.length + (patterns palette h).length ^ 2 := by
  rw [patterns, List.length_append, List.length_map, List.length_flatMap]
  simp only [List.length_map]
  change palette.length + ((patterns palette h).map
    (Function.const (Pattern C) (patterns palette h).length)).sum = _
  rw [List.map_const, List.sum_replicate, smul_eq_mul, pow_two]

/-- The height dependence is exponential in the leaf bound 2^h, with a
    base determined by the color palette and independent of site count. -/
theorem patterns_count (palette : List C) (h : ℕ) :
    (patterns palette h).length + 1 ≤ (palette.length + 1) ^ (2 ^ h) := by
  have base (n : ℕ) : palette.length ≤ (patterns palette n).length := by
    cases n with
    | zero => simp [patterns]
    | succ n => rw [patterns_step]; omega
  induction h with
  | zero => simp [patterns]
  | succ h ih =>
    rw [patterns_step, pow_succ 2 h, pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left ih 2)
    nlinarith [base h]

abbrev Row (V : Type) := ℚ × BTree.Shape V

def offer (D : V → V → Option ℚ) (x : V) (r : Row V) : Option (Row V) :=
  (D x r.2.root).map (fun d => (r.1 + d, r.2))

def best (D : V → V → Option ℚ) (x : V) (rows : List (Row V)) : Option (Row V) :=
  List.argmin Prod.fst (rows.filterMap (offer D x))

def combine (D : V → V → Option ℚ) (L R : List (Row V)) (x : V) : Option (Row V) :=
  match best D x L, best D x R with
  | some l, some r => some (l.1 + r.1, .join x l.2 r.2)
  | _, _ => none

private theorem best_mem {D : V → V → Option ℚ} {x : V} {rows : List (Row V)}
    {r : Row V} (hb : best D x rows = some r) :
    ∃ u ∈ rows, ∃ d, D x u.2.root = some d ∧ (u.1 + d, u.2) = r := by
  have hm : r ∈ rows.filterMap (offer D x) := List.argmin_mem hb
  obtain ⟨u, hu, hd⟩ := List.mem_filterMap.mp hm
  exact ⟨u, hu, Option.map_eq_some_iff.mp hd⟩

private theorem best_le [DecidableEq V] {D : V → V → Option ℚ} {x : V}
    {rows : List (Row V)} {u : Row V} {d : ℚ} (hu : u ∈ rows)
    (hd : D x u.2.root = some d) :
    ∃ r, best D x rows = some r ∧ r.1 ≤ u.1 + d := by
  have hm : (u.1 + d, u.2) ∈ rows.filterMap (offer D x) :=
    List.mem_filterMap.mpr ⟨u, hu, by simp [offer, hd]⟩
  unfold best
  cases hb : List.argmin Prod.fst (rows.filterMap (offer D x)) with
  | none => exact (List.ne_nil_of_mem hm (List.argmin_eq_none.mp hb)).elim
  | some r => exact ⟨r, rfl, (List.argmin_eq_some_iff.mp hb).2.1 _ hm⟩

variable [DecidableEq C]

def solve (D : V → V → Option ℚ) (vs ts : List V) (code : V → C) :
    Pattern C → List (Row V)
  | .leaf c =>
    (ts.filter (fun v => decide (code v = c))).map (fun v => (0, .leaf v))
  | .join l r =>
    let L := solve D vs ts code l
    let R := solve D vs ts code r
    vs.filterMap (combine D L R)

/-- For a leaf, each row comes from the list of eligible terminals.
    For a join, at most one row is returned per listed site. -/
theorem solve_length (D : V → V → Option ℚ) (vs ts : List V)
    (code : V → C) (p : Pattern C) :
    (solve D vs ts code p).length ≤ max vs.length ts.length := by
  cases p with
  | leaf c =>
    rw [solve, List.length_map]
    exact (List.length_filter_le _ _).trans (le_max_right _ _)
  | join l r =>
    rw [solve]
    exact (List.length_filterMap_le _ _).trans (le_max_left _ _)

private theorem combine_mem {D : V → V → Option ℚ} {L R : List (Row V)} {x : V}
    {q : Row V} (he : combine D L R x = some q) :
    ∃ u ∈ L, ∃ a, D x u.2.root = some a ∧
    ∃ v ∈ R, ∃ b, D x v.2.root = some b ∧
      (u.1 + a + (v.1 + b), BTree.Shape.join x u.2 v.2) = q := by
  cases hl : best D x L with
  | none => simp [combine, hl] at he
  | some l =>
    cases hr : best D x R with
    | none => simp [combine, hl, hr] at he
    | some r =>
      obtain ⟨u, hu, a, ha, rfl⟩ := best_mem hl
      obtain ⟨v, hv, b, hb, rfl⟩ := best_mem hr
      exact ⟨u, hu, a, ha, v, hv, b, hb, by simpa [combine, hl, hr] using he⟩

/-- Every stored row is a genuine placement. In particular, the apparent
    root of a child agrees with the physical endpoint used for its price. -/
theorem solve_sound (D : V → V → Option ℚ) (vs ts : List V) (code : V → C)
    (p : Pattern C) {q : Row V} (hm : q ∈ solve D vs ts code p) :
    ∃ t : BTree V, BTree.quoteShape D (fun z => (z : ℝ)) q.2 = some t ∧
      t.shape = q.2 ∧ pattern code t = p ∧ t.cost = (q.1 : ℝ) ∧
      ∀ x ∈ t.labels, x ∈ ts := by
  induction p generalizing q with
  | leaf c =>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨ht, hc⟩ := List.mem_filter.mp hx
    have he : code x = c := of_decide_eq_true hc
    refine ⟨.tip x, rfl, rfl, by simp [pattern, he], by simp [BTree.cost], ?_⟩
    simpa [BTree.labels] using ht
  | join l r ihl ihr =>
    obtain ⟨x, _, he⟩ := List.mem_filterMap.mp hm
    obtain ⟨u, hu, a, ha, v, hv, b, hb, rfl⟩ := combine_mem he
    obtain ⟨L, hL, hLs, hLp, hLc, hLt⟩ := ihl hu
    obtain ⟨R, hR, hRs, hRp, hRc, hRt⟩ := ihr hv
    refine ⟨.fork x L a R b, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [BTree.quoteShape, hL, hR, ha, hb]
    · simp only [BTree.shape, hLs, hRs]
    · simp only [pattern, hLp, hRp]
    · simp only [BTree.cost, hLc, hRc, Rat.cast_add, add_assoc]
    · intro y hy
      exact (List.mem_append.mp hy).elim (hLt y) (hRt y)

/-- With a complete distance lookup, solve returns a row at the target
    root of no greater cost. Both children are minimized *with* their
    attachment prices, independently at the fixed parent site. -/
theorem solve_le [DecidableEq V] (D : V → V → Option ℚ) (vs ts : List V)
    (code : V → C) (hv : ∀ x, x ∈ vs) (link : V → V → ℝ → Prop)
    (hd : ∀ x y c, link x y c → ∃ d, D x y = some d ∧ (d : ℝ) ≤ c)
    (t : BTree V) (hr : t.Routed link) (ht : ∀ x ∈ t.labels, x ∈ ts) :
    ∃ q ∈ solve D vs ts code (pattern code t),
      q.2.root = t.root ∧ (q.1 : ℝ) ≤ t.cost := by
  induction t with
  | tip x =>
    refine ⟨(0, .leaf x), ?_, rfl, by simp [BTree.cost]⟩
    refine List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨ht x List.mem_cons_self, ?_⟩, rfl⟩
    exact decide_eq_true rfl
  | fork x l a r b ihl ihr =>
    obtain ⟨hl, ha, hrt, hb⟩ := hr
    obtain ⟨u, hu, hu', hcu⟩ := ihl hl (fun y hy => ht y (List.mem_append_left _ hy))
    obtain ⟨v, hw, hw', hcv⟩ := ihr hrt (fun y hy => ht y (List.mem_append_right _ hy))
    obtain ⟨da, hda, hda'⟩ := hd _ _ _ ha
    obtain ⟨db, hdb, hdb'⟩ := hd _ _ _ hb
    rw [← hu'] at hda
    rw [← hw'] at hdb
    obtain ⟨A, hA, hcA⟩ := best_le hu hda
    obtain ⟨B, hB, hcB⟩ := best_le hw hdb
    refine ⟨(A.1 + B.1, .join x A.2 B.2), ?_, rfl, ?_⟩
    · rw [pattern, solve]
      exact List.mem_filterMap.mpr ⟨x, hv x, by simp [combine, hA, hB]⟩
    · have hA' := (Rat.cast_le (K := ℝ)).mpr hcA
      have hB' := (Rat.cast_le (K := ℝ)).mpr hcB
      simp only [BTree.cost, Rat.cast_add] at hA' hB' ⊢
      linarith

section Enumeration

variable [DecidableEq V] (G : Network V E) (es : List E) (price : E → ℚ)
    (vs ts : List V) (h : ℕ) (code : V → C) (palette : List C)

/-- The actual output contains shapes only. Their rational prices can be
    recovered from the very same distance lookup. -/
def enumerate : List (BTree.Shape V) :=
  (patterns palette h).flatMap fun p =>
    (solve (Distance.distance G es price) vs ts code p).map Prod.snd

theorem enumerate_length :
    (enumerate G es price vs ts h code palette).length ≤
      (palette.length + 1) ^ (2 ^ h) * max vs.length ts.length := by
  rw [enumerate, List.length_flatMap]
  apply le_trans (List.sum_le_length_nsmul _ (max vs.length ts.length) ?_)
  · rw [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (patterns_count palette h))
  · intro n hn
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hn
    rw [List.length_map]
    exact solve_length _ _ _ _ _

theorem sound {a : BTree.Shape V}
    (ha : a ∈ enumerate G es price vs ts h code palette) :
    ∃ r : BTree V,
      BTree.quoteShape (Distance.distance G es price) (fun q => (q : ℝ)) a = some r ∧
      r.shape = a ∧ r.height ≤ h ∧ ∀ x ∈ r.labels, x ∈ ts := by
  obtain ⟨p, hp, hb⟩ := List.mem_flatMap.mp ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
  obtain ⟨r, he, hs, hr, _, ht⟩ := solve_sound _ _ _ _ _ hq
  refine ⟨r, he, hs, ?_, ht⟩
  rw [← pattern_height code r, hr]
  exact patterns_height hp

variable [DecidableEq E]

/-- For each routed target tree the program produces a placement with the
    same root, height and ordered list of leaf colors, at no greater raw cost.
    The leaf labels can repeat. No color equality is assumed to imply site
    equality, and no fee or harmonic multiplier enters the minimization. -/
theorem complete_exact (hp : ∀ e, 0 ≤ price e) (he : ∀ e, e ∈ es)
    (hv : ∀ v, v ∈ vs) (hc : ∀ u ∈ ts, code u ∈ palette) (t : BTree V)
    (hr : t.Routed (Normalize.Route G (fun e => (price e : ℝ))))
    (hh : t.height ≤ h) (ht : ∀ v ∈ t.labels, v ∈ ts) :
    ∃ a ∈ enumerate G es price vs ts h code palette, ∃ r : BTree V,
      BTree.quoteShape (Distance.distance G es price) (fun q => (q : ℝ)) a = some r ∧
      r.shape = a ∧ r.root = t.root ∧ r.height = t.height ∧
      (∀ v ∈ r.labels, v ∈ ts) ∧ r.cost ≤ t.cost ∧ r.labels.map code = t.labels.map code := by
  have hd (x y : V) (c : ℝ) (hx : Normalize.Route G (fun e => (price e : ℝ)) x y c) :
      ∃ d, Distance.distance G es price x y = some d ∧ (d : ℝ) ≤ c := by
    obtain ⟨d, hq, _, hl⟩ := Distance.distance_table G es price hp he x y c hx
    exact ⟨d, hq, hl⟩
  have hm := pattern_mem palette h code t hh (fun x hx => hc x (ht x hx))
  obtain ⟨q, hq, hroot, hcost⟩ := solve_le _ vs ts code hv _ hd t hr ht
  obtain ⟨r, hquote, hs, heq, hc', ht'⟩ := solve_sound _ _ _ _ _ hq
  refine ⟨q.2, List.mem_flatMap.mpr ⟨pattern code t, hm, List.mem_map_of_mem hq⟩,
    r, hquote, hs, ?_, ?_, ht', hc'.trans_le hcost, ?_⟩
  · rw [← BTree.shape_root, hs, hroot]
  · rw [← pattern_height code r, heq, pattern_height]
  · rw [← pattern_labels code r, heq, pattern_labels]

theorem complete (hp : ∀ e, 0 ≤ price e) (he : ∀ e, e ∈ es)
    (hv : ∀ v, v ∈ vs) (hc : ∀ u ∈ ts, code u ∈ palette) (t : BTree V)
    (hr : t.Routed (Normalize.Route G (fun e => (price e : ℝ))))
    (hh : t.height ≤ h) (ht : ∀ v ∈ t.labels, v ∈ ts) :
    ∃ a ∈ enumerate G es price vs ts h code palette, ∃ r : BTree V,
      BTree.quoteShape (Distance.distance G es price) (fun q => (q : ℝ)) a = some r ∧
      r.height ≤ h ∧ (∀ v ∈ r.labels, v ∈ ts) ∧ r.cost ≤ t.cost ∧
      ∀ x ∈ t.labels, ∃ y ∈ r.labels, code y = code x := by
  obtain ⟨a, ha, r, hq, _, _, hh', ht', hcost, hcolors⟩ :=
    complete_exact G es price vs ts h code palette hp he hv hc t hr hh ht
  refine ⟨a, ha, r, hq, hh'.trans_le hh, ht', hcost, ?_⟩
  intro x hx
  apply List.mem_map.mp
  rw [hcolors]
  exact List.mem_map_of_mem hx

end Enumeration

end KSum.Table

/-! One explicit family of color tables for every threshold row. Objects
    can reuse a site number across rows. The row position in the color
    vector already determines which partition the color refers to. -/

namespace KSum.Colors

/-- All color vectors of length M, enumerated without a choice of order. -/
def vectors (c : ℕ) : ℕ → List (List (Fin c))
  | 0 => [[]]
  | M + 1 =>
    let tail := vectors c M
    (List.finRange c).flatMap fun x => tail.map (List.cons x)

theorem vectors_mem {c M : ℕ} (f : Fin M → Fin c) : List.ofFn f ∈ vectors c M := by
  induction M with
  | zero => simp [vectors]
  | succ M ih =>
    rw [vectors, List.ofFn_succ]
    exact List.mem_flatMap.mpr ⟨f 0, List.mem_finRange _, List.mem_map_of_mem (ih _)⟩

theorem vectors_length (c M : ℕ) : (vectors c M).length = c ^ M := by
  induction M with
  | zero => simp [vectors]
  | succ M ih =>
    rw [vectors, List.length_flatMap]
    simp only [List.length_map]
    change ((List.finRange c).map (Function.const (Fin c) (vectors c M).length)).sum = _
    rw [List.map_const, List.sum_replicate, smul_eq_mul, List.length_finRange, ih,
      pow_succ, Nat.mul_comm]

variable {V E : Type} [DecidableEq V]

/-- The extra position makes this total even on an incomplete vertex list.
    On a complete list all actual sites have distinct first occurrences. -/
def index (vs : List V) (x : V) : Fin (vs.length + 1) :=
  ⟨vs.idxOf x, Nat.lt_succ_of_le List.idxOf_le_length⟩

theorem index_injective {vs : List V} (hv : ∀ v, v ∈ vs) :
    Function.Injective (index vs) := by
  intro x y he
  exact (List.idxOf_inj (y := y) (hv x)).mp (congrArg Fin.val he)

def code {M c : ℕ} (vs : List V) (row : Fin M → V → V)
    (f : Fin (vs.length + 1) → Fin c) (x : V) : List (Fin c) :=
  List.ofFn fun i => f (index vs (row i x))

def budget (h M : ℕ) : ℕ := 2 ^ h * M

variable (G : Network V E) (es : List E) (price : E → ℚ)
    (vs ts : List V) (h M : ℕ) (row : Fin M → V → V)

/-- The list is independent of the target tree. It covers the case of
    repeated leaf labels and even M = 0. -/
def menu : List (BTree.Shape V) :=
  let palette := vectors (PerfectHash.colors (budget h M)) M
  (PerfectHash.family (vs.length + 1) (budget h M)).flatMap fun f =>
    Table.enumerate G es price vs ts h (code vs row f) palette

theorem menu_length :
    (menu G es price vs ts h M row).length ≤ (vs.length + 2) ^ 2 *
      ((PerfectHash.colors (budget h M) ^ M + 1) ^ (2 ^ h) * max vs.length ts.length) := by
  rw [menu, List.length_flatMap]
  apply le_trans (List.sum_le_length_nsmul _
    ((PerfectHash.colors (budget h M) ^ M + 1) ^ (2 ^ h) * max vs.length ts.length) ?_)
  · rw [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (PerfectHash.family_size _ _)
  · intro n hn
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hn
    simpa only [vectors_length] using Table.enumerate_length G es price vs ts h
      (code vs row f) (vectors (PerfectHash.colors (budget h M)) M)

theorem sound {a : BTree.Shape V} (ha : a ∈ menu G es price vs ts h M row) :
    ∃ r : BTree V,
      BTree.quoteShape (Distance.distance G es price) (fun q => (q : ℝ)) a = some r ∧
      r.shape = a ∧ r.height ≤ h ∧ ∀ x ∈ r.labels, x ∈ ts := by
  obtain ⟨f, _, hm⟩ := List.mem_flatMap.mp ha
  exact Table.sound _ _ _ _ _ _ _ _ hm

/-- Every routed target has a representative in the menu that costs no
    more and meets at least as many parts in every input row simultaneously.
    The same returned tree witnesses all rows. -/
theorem complete [DecidableEq E] (hp : ∀ e, 0 ≤ price e) (he : ∀ e, e ∈ es)
    (hv : ∀ v, v ∈ vs) (t : BTree V)
    (hr : t.Routed (Normalize.Route G (fun e => (price e : ℝ))))
    (hh : t.height ≤ h) (ht : ∀ v ∈ t.labels, v ∈ ts) :
    ∃ a ∈ menu G es price vs ts h M row, ∃ r : BTree V,
      BTree.quoteShape (Distance.distance G es price) (fun q => (q : ℝ)) a = some r ∧
      r.height ≤ h ∧ (∀ v ∈ r.labels, v ∈ ts) ∧ r.cost ≤ t.cost ∧
      ∀ i, parts t.labels.toFinset (row i) ≤ parts r.labels.toFinset (row i) := by
  have hsize : (Finset.univ : Finset (Fin M)).card * t.labels.toFinset.card ≤ budget h M := by
    rw [Finset.card_univ, Fintype.card_fin, Nat.mul_comm, budget]
    exact Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans
      (t.labels_len_le.trans (Nat.pow_le_pow_right (by decide) hh)))
  obtain ⟨f, hf, hinj⟩ := PerfectHash.family_simultaneous (vs.length + 1) (budget h M)
    Finset.univ t.labels.toFinset (fun i => index vs ∘ row i) hsize
  obtain ⟨a, ha, r, hq, hrh, hrt, hcost, hmatch⟩ :=
    Table.complete G es price vs ts h (code vs row f)
      (vectors (PerfectHash.colors (budget h M)) M) hp he hv
      (fun _ _ => vectors_mem _) t hr hh ht
  refine ⟨a, List.mem_flatMap.mpr ⟨f, hf, ha⟩, r, hq, hrh, hrt, hcost, ?_⟩
  intro i
  have hm (x : V) (hx : x ∈ t.labels.toFinset) :
      ∃ y ∈ r.labels.toFinset, f (index vs (row i y)) = f (index vs (row i x)) := by
    obtain ⟨y, hy, heq⟩ := hmatch x (List.mem_toFinset.mp hx)
    exact ⟨y, List.mem_toFinset.mpr hy, congrFun (List.ofFn_injective heq) i⟩
  have hcomp := PerfectHash.row_transfer t.labels.toFinset r.labels.toFinset
    (index vs ∘ row i) f (hinj i (Finset.mem_univ i)).1 hm
  rw [← Finset.image_image, ← Finset.image_image,
    Finset.card_image_of_injective _ (index_injective hv),
    Finset.card_image_of_injective _ (index_injective hv)] at hcomp
  exact hcomp

end KSum.Colors
