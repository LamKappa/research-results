import KSum.Routing

/-! Executable anchor choices for a bounded-height binary component.
Each fork emits the pair of child anchors and offers both possible continuing
anchors. Edge lists are supports: their order has no effect on the bill.
The computation uses rational shortest routes only. The finite harmonic
comparison and reserve charges below belong exclusively to the proof. -/

namespace KSum.Anchor
open scoped BigOperators

variable {V E : Type}

abbrev Pool (V E : Type) := List (V × V) × ((V × V) → List E)

/-- Links and their supports, with the selected leaf and a physical
connection from the current site to that leaf. -/
structure Branch (V E : Type) where
  links : List (V × V)
  paths : V × V → List E
  key : V
  trail : List E

def leaf (v : V) : Branch V E := ⟨[], fun _ => [], v, []⟩

/-- Distance.shortest returns the last edge first. Reverse its support
before extending the site-to-anchor trail. -/
def prepend (s : Branch V E) (p : List E) : Branch V E :=
  {s with trail := p.reverse ++ s.trail}

variable [DecidableEq V]

/-- The newly formed link takes priority over both child tables. For any
other repeated pair the left route takes priority. A query descends into
at most one child. -/
def combine (left : Bool) (l r : Branch V E) : Branch V E where
  links := (l.key,r.key) :: (l.links ++ r.links)
  paths := fun j => if j = (l.key,r.key) then l.trail.reverse ++ r.trail
    else if j ∈ l.links then l.paths j else r.paths j
  key := if left then l.key else r.key
  trail := if left then l.trail else r.trail

def choices (A B : List E) (L R : List (Branch V E)) : List (Branch V E) :=
  L.flatMap (fun l => R.flatMap (fun r =>
    let s := prepend l A
    let t := prepend r B
    [combine true s t, combine false s t]))

/-- Evaluate the two physical links at each fork once, before forming
the Cartesian product of the two lists. An unavailable link kills this shape. -/
def enumerate (G : Network V E) (es : List E) (price : E → ℚ) :
    BTree.Shape V → List (Branch V E)
  | .leaf v => [leaf v]
  | .join v L R =>
    match Distance.shortest G es price v L.root, Distance.shortest G es price v R.root with
    | some (_, A), some (_, B) =>
      choices A B (enumerate G es price L) (enumerate G es price R)
    | _, _ => []

def generate (G : Network V E) (es : List E) (price : E → ℚ)
    (a : BTree.Shape V) : List (Pool V E) :=
  (enumerate G es price a).map (fun s => (s.links, s.paths))

private theorem mem_choices {A B : List E} {L R : List (Branch V E)} {l r : Branch V E}
    (hl : l ∈ L) (hr : r ∈ R) (left : Bool) :
    combine left (prepend l A) (prepend r B) ∈ choices A B L R := by
  refine List.mem_flatMap.mpr ⟨l, hl, List.mem_flatMap.mpr ⟨r, hr, ?_⟩⟩
  cases left <;> simp

def forks : BTree.Shape V → ℕ
  | .leaf _ => 0
  | .join _ L R => forks L + forks R + 1

omit [DecidableEq V] in
theorem forks_bound (a : BTree.Shape V) : forks a + 1 ≤ 2 ^ a.height := by
  induction a with
  | leaf v => exact le_rfl
  | join v L R ihL ihR =>
    have hL := ihL.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left L.height R.height))
    have hR := ihR.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right L.height R.height))
    rw [forks, BTree.Shape.height, pow_add, pow_one]
    omega

private theorem choices_length (A B : List E) (L R : List (Branch V E)) :
    (choices A B L R).length = L.length * R.length * 2 := by
  simp [choices, List.length_flatMap, Nat.mul_assoc]

private theorem enumerate_length (G : Network V E) (es : List E)
    (price : E → ℚ) (a : BTree.Shape V) :
    (enumerate G es price a).length ≤ 2 ^ forks a := by
  induction a with
  | leaf v => exact le_rfl
  | join v L R ihL ihR =>
    rw [enumerate]
    split
    · rw [choices_length, forks, pow_succ, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul ihL ihR)
    · exact Nat.zero_le _

/-- Number of emitted pools as a function of the shape height. -/
theorem generate_length (G : Network V E) (es : List E)
    (price : E → ℚ) (a : BTree.Shape V) :
    (generate G es price a).length ≤ 2 ^ (2 ^ a.height - 1) := by
  rw [generate, List.length_map]
  apply (enumerate_length _ _ _ _).trans
  exact Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt (forks_bound a))

private theorem choose_from {A B : List E} {L R : List (Branch V E)} {s : Branch V E}
    (hs : s ∈ choices A B L R) :
    ∃ l ∈ L, ∃ r ∈ R, ∃ left, s = combine left (prepend l A) (prepend r B) := by
  obtain ⟨l,hl,hr⟩ := List.mem_flatMap.mp hs
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hr
  refine ⟨l,hl,r,hr,?_⟩
  rcases List.mem_cons.mp h with h | h
  · exact ⟨true,h⟩
  · exact ⟨false,List.mem_singleton.mp h⟩

private theorem enumerate_size {G : Network V E} {es : List E}
    {price : E → ℚ} {a : BTree.Shape V} {s : Branch V E}
    (hs : s ∈ enumerate G es price a) :
    s.links.length = forks a ∧ s.trail.length ≤ a.height * es.length ∧
      ∀ j, (s.paths j).length ≤ 2 * (a.height * es.length) := by
  induction a generalizing s with
  | leaf v =>
    rw [List.mem_singleton.mp hs]
    simp [leaf, forks]
  | join v L R ihL ihR =>
    have h : ∃ (c d : ℚ) (A B : List E),
        Distance.shortest G es price v L.root = some (c,A) ∧
        Distance.shortest G es price v R.root = some (d,B) ∧
        s ∈ choices A B (enumerate G es price L) (enumerate G es price R) := by
      rw [enumerate] at hs
      split at hs
      · exact ⟨_, _, _, _, by assumption, by assumption, hs⟩
      · simp at hs
    obtain ⟨c,d,A,B,hA,hB,hS⟩ := h
    obtain ⟨l,hl,r,hr,left,rfl⟩ := choose_from hS
    obtain ⟨el,tl,pl⟩ := ihL hl
    obtain ⟨er,tr,pr⟩ := ihR hr
    have hA' : A.length ≤ es.length := (Distance.shortest_walk hA).2.2.1
    have hB' : B.length ≤ es.length := (Distance.shortest_walk hB).2.2.1
    have hl' := Nat.mul_le_mul_right es.length (le_max_left L.height R.height)
    have hr' := Nat.mul_le_mul_right es.length (le_max_right L.height R.height)
    simp only [combine, prepend, forks, List.length_cons, List.length_append, el, er,
      BTree.Shape.height, Nat.add_mul, Nat.one_mul]
    refine ⟨trivial, ?_, ?_⟩
    · split <;> simp only [List.length_append, List.length_reverse] <;> omega
    · intro j
      have h₁ := pl j
      have h₂ := pr j
      change (if j = (l.key, r.key) then (A.reverse ++ l.trail).reverse ++ (B.reverse ++ r.trail)
        else if j ∈ l.links then l.paths j else r.paths j).length ≤ _
      split_ifs
      · simp only [List.length_append, List.length_reverse]
        omega
      · omega
      · omega

/-- All emitted pools have short link lists and short physical supports,
including queries outside the link list. -/
theorem generate_size {G : Network V E} {es : List E}
    {price : E → ℚ} {a : BTree.Shape V} {z : Pool V E}
    (hz : z ∈ generate G es price a) :
    z.1.length + 1 ≤ 2 ^ a.height ∧
      ∀ j, (z.2 j).length ≤ 2 * (a.height * es.length) := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hl,_,hp⟩ := enumerate_size hs
  exact ⟨hl.symm ▸ forks_bound a,hp⟩

/-- Exact finite coefficient for height h. -/
noncomputable def bound (h : ℕ) : ℝ :=
  ∑ j ∈ Finset.range h, (1 / 2 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)

theorem bound_nonneg (h : ℕ) : 0 ≤ bound h :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem bound_le_log (h : ℕ) : bound h ≤ Real.log 4 := geometric_harmonic_bound h

theorem bound_mono : Monotone bound := by
  intro m h hm
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun _ _ _ => by positivity)

/-- An exact rational version for comparisons in a search procedure. -/
def coefficient : ℕ → ℚ
  | 0 => 0
  | n + 1 => coefficient n + (1 / 2 : ℚ) ^ n / ((n + 1 : ℕ) : ℚ)

theorem coefficient_cast (h : ℕ) : (coefficient h : ℝ) = bound h := by
  induction h with
  | zero => simp [coefficient, bound]
  | succ h ih =>
    rw [coefficient, Rat.cast_add, ih]
    unfold bound
    rw [Finset.sum_range_succ]
    push_cast
    rfl

namespace Analysis

/-- If m uses have occurred, reserve the remaining geometric tail up
to the fixed height h. At m = h the reserve equals H m. -/
private noncomputable def reserve (h m : ℕ) : ℝ :=
  H m + (2 : ℝ) ^ m * (bound h - bound m)

private theorem reserve_zero (h : ℕ) : reserve h 0 = bound h := by simp [reserve, bound]

private theorem H_le_reserve {h m : ℕ} (hm : m ≤ h) : H m ≤ reserve h m := by
  unfold reserve
  exact le_add_of_nonneg_right
    (mul_nonneg (by positivity) (sub_nonneg.mpr (bound_mono hm)))

private theorem reserve_split (h m : ℕ) :
    reserve h (m + 1) + H (m + 1) = 2 * reserve h m := by
  have hp : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have hh := congrArg (fun x : ℝ => x / ((m + 1 : ℕ) : ℝ)) hp
  have hb : bound (m + 1) = bound m + (1 / 2 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ) :=
    Finset.sum_range_succ _ _
  unfold reserve
  rw [hb, H_succ, pow_succ]
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

private theorem H_add_bound (m n : ℕ) : H (m + n) ≤ H m + H n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, H_succ, H_succ n, ← add_assoc]
    exact add_le_add ih (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by exact_mod_cast (by omega : n + 1 ≤ m + n + 1)))

/-- A separate copy of a physical route. The reserve applies exactly to
copies on the path from the current root to the selected terminal. -/
private structure Copy (E : Type) where
  path : Finset E
  load : ℕ
  held : Bool

private noncomputable def charge (height : ℕ) (price : E → ℝ) : List (Copy E) → ℝ
  | [] => 0
  | c :: cs => Physical.bill price c.path * (if c.held then reserve height c.load else H c.load)
      + charge height price cs

private def settle (keep : Bool) : List (Copy E) → List (Copy E)
  | [] => []
  | c :: cs =>
    (if c.held then ⟨c.path, c.load + 1, keep⟩ else c) :: settle keep cs

private theorem charge_append (height : ℕ) (price : E → ℝ) (xs ys : List (Copy E)) :
    charge height price (xs ++ ys) = charge height price xs + charge height price ys := by
  induction xs with
  | nil => simp [charge]
  | cons c xs ih => simp only [List.cons_append, charge, ih, add_assoc]

private theorem charge_split (height : ℕ) (price : E → ℝ) (xs : List (Copy E)) :
    charge height price (settle true xs) + charge height price (settle false xs) =
      2 * charge height price xs := by
  induction xs with
  | nil => simp [settle, charge]
  | cons c xs ih =>
    have h := congrArg (fun x : ℝ => Physical.bill price c.path * x) (reserve_split height c.load)
    cases hb : c.held <;> simp only [settle, charge, hb, Bool.false_eq_true,
      ite_false, ite_true] <;> linarith only [ih, h]

private theorem settle_bounded {xs : List (Copy E)} {n : ℕ} (keep : Bool)
    (hb : ∀ c ∈ xs, c.load ≤ n) :
    ∀ c ∈ settle keep xs, c.load ≤ n + 1 := by
  induction xs with
  | nil => simp [settle]
  | cons c cs ih =>
    have hc := hb c List.mem_cons_self
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · split
      · exact Nat.succ_le_succ hc
      · exact Nat.le_succ_of_le hc
    · exact ih (fun u hu => hb u (List.mem_cons_of_mem _ hu)) _ hd

variable [DecidableEq E]

private def support : List (Copy E) → Finset E
  | [] => ∅
  | c :: cs => if c.held then c.path ∪ support cs else support cs

private def slots (e : E) : List (Copy E) → ℕ
  | [] => 0
  | c :: cs => (if e ∈ c.path then c.load else 0) + slots e cs

private theorem support_append (xs ys : List (Copy E)) :
    support (xs ++ ys) = support xs ∪ support ys := by
  induction xs with
  | nil => simp [support]
  | cons c xs ih =>
    cases hb : c.held <;> simp [support, hb, ih, Finset.union_assoc]

private theorem support_settle (keep : Bool) (xs : List (Copy E)) :
    support (settle keep xs) = if keep then support xs else ∅ := by
  induction xs with
  | nil => simp [support, settle]
  | cons c xs ih =>
    cases hb : c.held <;> cases keep <;> simp [support, settle, hb, ih]

private theorem slots_append (e : E) (xs ys : List (Copy E)) :
    slots e (xs ++ ys) = slots e xs + slots e ys := by
  induction xs with
  | nil => simp [slots]
  | cons c xs ih => simp only [List.cons_append, slots, ih, add_assoc]

private theorem slots_settle (e : E) (keep : Bool) (xs : List (Copy E)) :
    slots e xs + (if e ∈ support xs then 1 else 0) ≤ slots e (settle keep xs) := by
  induction xs with
  | nil => simp [slots, settle, support]
  | cons c xs ih =>
    cases hb : c.held <;> by_cases he : e ∈ c.path <;>
      simp [slots, support, settle, hb, he] <;> split_ifs at * <;> omega

/-- Reusing the same physical ID on several routes costs at most the
sum charged to the separate copies, by subadditivity of H. -/
private theorem slots_charge [Fintype E] (height : ℕ) (price : E → ℝ) (hp : ∀ e, 0 ≤ price e)
    (xs : List (Copy E)) (bounded : ∀ c ∈ xs, c.load ≤ height) :
    (∑ e : E, price e * H (slots e xs)) ≤ charge height price xs := by
  induction xs with
  | nil => simp [slots, charge]
  | cons c xs ih =>
    let z := if c.held then reserve height c.load else H c.load
    have hz : H c.load ≤ z := by
      unfold z
      split
      · exact H_le_reserve (bounded c List.mem_cons_self)
      · exact le_rfl
    calc
      _ ≤ ∑ e : E, ((if e ∈ c.path then price e * z else 0) + price e * H (slots e xs)) := by
        apply Finset.sum_le_sum
        intro e _
        by_cases he : e ∈ c.path
        · simp only [slots, he, ite_true, ← mul_add]
          exact mul_le_mul_of_nonneg_left
            ((H_add_bound _ _).trans (add_le_add_left hz _)) (hp e)
        · simp [slots, he]
      _ ≤ charge height price (c :: xs) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter, ← Finset.sum_mul, charge]
        exact add_le_add le_rfl (ih (fun d hd => bounded d (List.mem_cons_of_mem _ hd)))

omit [DecidableEq V] in
private theorem reverse_reach (G : Network V E) {A : Finset E}
    {x y : V} (h : Physical.Reach G A x y) : Physical.Reach G A y x := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    exact Network.compose G (.tail .refl (G.adj_symm step)) ih

/-- One projected route is sufficient for a repeated pair of labels.
Give priority to the new pair, then to the left subtree. -/
private def gluePaths (S : Finset (V × V)) (L R : V × V → Finset E)
    (a b : V) (A B : Finset E) (j : V × V) : Finset E :=
  if j = (a, b) then A ∪ B else if j ∈ S then L j else R j

private theorem glue_routed (G : Network V E)
    {S T : Finset (V × V)} {L R : V × V → Finset E} {a b x : V} {A B : Finset E}
    (hl : routed G S L) (hr : routed G T R)
    (ha : Physical.Reach G A x a) (hb : Physical.Reach G B x b) :
    routed G (insert (a,b) (S ∪ T)) (gluePaths S L R a b A B) := by
  intro j hj
  by_cases eq : j = (a,b)
  · subst j
    simp only [gluePaths, ite_true]
    exact Network.compose G
      (Physical.reach_mono G Finset.subset_union_left (reverse_reach G ha))
      (Physical.reach_mono G Finset.subset_union_right hb)
  have hm := (Finset.mem_insert.mp hj).resolve_left eq
  by_cases hs : j ∈ S
  · simpa [gluePaths, eq, hs] using hl j hs
  · simpa [gluePaths, eq, hs] using hr j ((Finset.mem_union.mp hm).resolve_left hs)

private theorem glue_inside {S T : Finset (V × V)} {K M : Finset V} {a b : V}
    (hs : inside S K) (ht : inside T M) (ha : a ∈ K) (hb : b ∈ M) :
    inside (insert (a,b) (S ∪ T)) (K ∪ M) := by
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact ⟨Finset.mem_union_left _ ha, Finset.mem_union_right _ hb⟩
  rcases Finset.mem_union.mp hj with hj | hj
  · exact ⟨Finset.mem_union_left _ (hs j hj).1, Finset.mem_union_left _ (hs j hj).2⟩
  · exact ⟨Finset.mem_union_right _ (ht j hj).1, Finset.mem_union_right _ (ht j hj).2⟩

private theorem glue_spans {S T : Finset (V × V)} {K M : Finset V} {a b : V}
    (hs : spans (pairs V) S K) (ht : spans (pairs V) T M) (ha : a ∈ K) (hb : b ∈ M) :
    spans (pairs V) (insert (a,b) (S ∪ T)) (K ∪ M) := by
  let U := insert (a,b) (S ∪ T)
  have hab : Physical.Reach (pairs V) U a b :=
    .tail .refl ⟨(a,b), by simp [U, Physical.active], Or.inl rfl⟩
  have link (v : V) (hv : v ∈ K ∪ M) : Physical.Reach (pairs V) U a v := by
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Physical.reach_mono _ (Finset.subset_union_left.trans
        (Finset.subset_insert ..)) (hs _ ha _ hv)
    · exact Network.compose _ hab
        (Physical.reach_mono _ (Finset.subset_union_right.trans
          (Finset.subset_insert ..)) (ht _ hb _ hv))
  intro u hu v hv
  exact Network.compose _ (reverse_reach _ (link u hu)) (link v hv)

/-- The new physical path is counted once for every ID in its union.
Discarding redundant routes for repeated ordered pairs cannot increase the load. -/
private theorem glue_load (e : E) (S T : Finset (V × V)) (L R : V × V → Finset E)
    (a b : V) (A B : Finset E) :
    (tags (insert (a,b) (S ∪ T)) (gluePaths S L R a b A B) e).card ≤
      (tags S L e).card + (tags T R e).card +
      (if e ∈ A then 1 else 0) + (if e ∈ B then 1 else 0) := by
  let new : Finset (V × V) := if e ∈ A ∪ B then {(a,b)} else ∅
  have sub : tags (insert (a,b) (S ∪ T)) (gluePaths S L R a b A B) e ⊆
      (tags S L e ∪ tags T R e) ∪ new := by
    intro j hj
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hj
    by_cases eq : j = (a,b)
    · subst j
      have hem : e ∈ A ∪ B := by simpa only [gluePaths, ite_true] using he
      exact Finset.mem_union_right _ (by simp [new, hem])
    · apply Finset.mem_union_left
      by_cases hs : j ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hs, by simpa [gluePaths, eq, hs] using he⟩)
      · have ht := (Finset.mem_union.mp ((Finset.mem_insert.mp hm).resolve_left eq)).resolve_left hs
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨ht, by simpa [gluePaths, eq, hs] using he⟩)
  have hnew : new.card ≤ (if e ∈ A then 1 else 0) + (if e ∈ B then 1 else 0) := by
    by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> simp [new, ha, hb]
  rw [add_assoc _ (if e ∈ A then 1 else 0)]
  exact ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add (Finset.card_union_le _ _) hnew)

private def routes (s : Branch V E) (j : V × V) := (s.paths j).toFinset

omit [DecidableEq E] in
private theorem combine_links (left : Bool) (l r : Branch V E) :
    (combine left l r).links.toFinset =
      insert (l.key,r.key) (l.links.toFinset ∪ r.links.toFinset) := by
  simp only [combine, List.toFinset_cons, List.toFinset_append]

private theorem combine_routes (left : Bool) (l r : Branch V E) :
    routes (combine left l r) =
      gluePaths l.links.toFinset (routes l) (routes r) l.key r.key
        l.trail.toFinset r.trail.toFinset := by
  funext j
  by_cases eq : j = (l.key,r.key)
  · simp [routes, combine, gluePaths, eq]
  · by_cases hj : j ∈ l.links <;> simp [routes, combine, gluePaths, eq, hj]

/-- The executable branch records the anchor and its precise physical
support. Copies are a proof device. Every copy has been used at most
n times in a subtree of height n, regardless of repeated physical IDs. -/
private def good (G : Network V E) (price : E → ℝ) (h n : ℕ)
    (x : V) (K : Finset V) (cost : ℝ) (s : Branch V E) : Prop :=
  ∃ xs : List (Copy E),
    inside s.links.toFinset K ∧ spans (pairs V) s.links.toFinset K ∧
    routed G s.links.toFinset (routes s) ∧ s.key ∈ K ∧
    Physical.Reach G s.trail.toFinset x s.key ∧ s.trail.toFinset = support xs ∧
    (∀ e, (tags s.links.toFinset (routes s) e).card ≤ slots e xs) ∧
    (∀ c ∈ xs, c.load ≤ n) ∧ charge h price xs ≤ bound h * cost

private theorem prepend_good {G : Network V E} {price : E → ℝ}
    {h n : ℕ} {x y : V} {K : Finset V} {cost length : ℝ} {s : Branch V E} {p : List E}
    (ht : good G price h n y K cost s)
    (hr : Physical.Reach G p.toFinset x y) (hb : Physical.bill price p.toFinset ≤ length) :
    good G price h n x K (cost + length) (prepend s p) := by
  obtain ⟨xs, hi, hs, hp, ha, hx, he, hslots, hn, hc⟩ := ht
  refine ⟨⟨p.toFinset, 0, true⟩ :: xs, hi, hs, hp, ha, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [prepend, List.toFinset_append, List.toFinset_reverse]
    exact Network.compose G
      (Physical.reach_mono G Finset.subset_union_left hr)
      (Physical.reach_mono G Finset.subset_union_right hx)
  · simp only [prepend, List.toFinset_append, List.toFinset_reverse, he, support, ite_true]
  · intro e
    simp only [slots, ite_self, Nat.zero_add]
    exact hslots e
  · intro c hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact Nat.zero_le _
    · exact hn c hm
  · simp only [charge, ite_true, reserve_zero]
    rw [mul_add, add_comm, mul_comm (Physical.bill price p.toFinset)]
    exact add_le_add hc (mul_le_mul_of_nonneg_left hb (bound_nonneg h))

/-- The sum over the two orientations of this fork is exactly twice
the sum of the two child charges. Both orientations occur in choices. -/
private theorem combine_good {G : Network V E} {price : E → ℝ}
    {h n m : ℕ} {x : V} {K M : Finset V} {c d : ℝ} {l r : Branch V E}
    (hl : good G price h n x K c l) (hr : good G price h m x M d r) :
    ∃ left, good G price h (max n m + 1) x (K ∪ M) (c + d) (combine left l r) := by
  obtain ⟨xs, his, hss, hrl, ha, hx, ex, hsl, hnl, hcl⟩ := hl
  obtain ⟨ys, hit, hst, hrr, hb, hy, ey, hsr, hnr, hcr⟩ := hr
  let U := insert (l.key,r.key) (l.links.toFinset ∪ r.links.toFinset)
  let P := gluePaths l.links.toFinset (routes l) (routes r) l.key r.key
    l.trail.toFinset r.trail.toFinset
  have hu := glue_inside his hit ha hb
  have hs := glue_spans hss hst ha hb
  have hp := glue_routed G hrl hrr hx hy
  have hlower (u v : Bool) (e : E) :
      (tags U P e).card ≤ slots e (settle u xs ++ settle v ys) := by
    rw [slots_append]
    apply (glue_load e l.links.toFinset r.links.toFinset (routes l) (routes r)
      l.key r.key l.trail.toFinset r.trail.toFinset).trans
    rw [ex, ey]
    have h₁ := hsl e
    have h₂ := hsr e
    have h₃ := slots_settle e u xs
    have h₄ := slots_settle e v ys
    omega
  have hbound (u v : Bool) (z : Copy E) (hz : z ∈ settle u xs ++ settle v ys) :
      z.load ≤ max n m + 1 := by
    rcases List.mem_append.mp hz with hz | hz
    · exact (settle_bounded u hnl z hz).trans (Nat.succ_le_succ (le_max_left _ _))
    · exact (settle_bounded v hnr z hz).trans (Nat.succ_le_succ (le_max_right _ _))
  by_cases left : charge h price (settle true xs) + charge h price (settle false ys) ≤
      bound h * (c + d)
  · refine ⟨true, settle true xs ++ settle false ys, ?_⟩
    rw [combine_links, combine_routes]
    refine ⟨hu, hs, hp, Finset.mem_union_left _ ha, hx, ?_, hlower _ _, hbound _ _, ?_⟩
    · simp [combine, support_append, support_settle, ex]
    · rwa [charge_append]
  · refine ⟨false, settle false xs ++ settle true ys, ?_⟩
    rw [combine_links, combine_routes]
    refine ⟨hu, hs, hp, Finset.mem_union_right _ hb, hy, ?_, hlower _ _, hbound _ _, ?_⟩
    · simp [combine, support_append, support_settle, ey]
    · rw [charge_append]
      linarith only [left, charge_split h price xs, charge_split h price ys, hcl, hcr]

private theorem quoted_children {V : Type} {distance : V → V → Option ℚ}
    {x : V} {L R : BTree.Shape V} {t : BTree V}
    (hq : BTree.quoteShape distance (fun q => (q : ℝ)) (.join x L R) = some t) :
    ∃ (l r : BTree V) (a b : ℚ),
      BTree.quoteShape distance (fun q => (q : ℝ)) L = some l ∧
      BTree.quoteShape distance (fun q => (q : ℝ)) R = some r ∧
      distance x L.root = some a ∧ distance x R.root = some b ∧
      t = .fork x l a r b := by
  rw [BTree.quoteShape] at hq
  split at hq
  · exact ⟨_, _, _, _, by assumption, by assumption, by assumption, by assumption,
      (Option.some.inj hq).symm⟩
  · contradiction

private theorem build {G : Network V E} {es : List E} {price : E → ℚ}
    (hp : ∀ e, 0 ≤ price e) (h : ℕ) (a : BTree.Shape V) {t : BTree V}
    (hq : BTree.quoteShape (Distance.distance G es price) (fun q => (q : ℝ)) a = some t) :
    t.root = a.root ∧
    ∃ s ∈ enumerate G es price a, good G (fun e => (price e : ℝ)) h
      t.height t.root t.labels.toFinset t.cost s := by
  induction a generalizing t with
  | leaf x =>
    simp only [BTree.quoteShape, Option.some.injEq] at hq
    subst t
    refine ⟨rfl, leaf x, List.mem_singleton.mpr rfl, [], ?_, ?_, ?_, ?_, .refl, rfl, ?_, ?_, ?_⟩
    · simp [leaf, inside]
    · intro u hu v hv
      simp [BTree.labels] at hu hv
      rw [hu, hv]
    · simp [leaf, routed]
    · simp [leaf, BTree.labels]
    · intro e
      change (tags (∅ : Finset (V × V)) (routes (leaf x)) e).card ≤ 0
      simp [tags]
    · simp
    · simp [charge, BTree.cost]
  | join v L R ihL ihR =>
    obtain ⟨l, r, a, b, hL, hR, ha, hb, rfl⟩ := quoted_children hq
    obtain ⟨eL, s, hs, hsl⟩ := ihL hL
    obtain ⟨eR, u, hu, hsr⟩ := ihR hR
    obtain ⟨A, hl, pathL, costL⟩ := Distance.distance_sound hp ha
    obtain ⟨B, hr, pathR, costR⟩ := Distance.distance_sound hp hb
    rw [eL] at hsl
    rw [eR] at hsr
    obtain ⟨left, hgood⟩ := combine_good
      (prepend_good hsl pathL costL) (prepend_good hsr pathR costR)
    refine ⟨rfl, combine left (prepend s A) (prepend u B), ?_, ?_⟩
    · rw [enumerate, hl, hr]
      exact mem_choices hs hu left
    · rw [BTree.cost, add_assoc _ r.cost, BTree.labels, List.toFinset_append]
      exact hgood

end Analysis

variable [DecidableEq E] [Fintype E]

/-- A quoted shape of height at most h yields a generated witness pool
that connects all its labels. The comparison is against its original
quoted cost. No injectivity of leaf labels or physical routes is assumed. -/
theorem generate_good {G : Network V E} {es : List E} {price : E → ℚ}
    {a : BTree.Shape V} {t : BTree V} {h : ℕ} (hp : ∀ e, 0 ≤ price e)
    (hq : BTree.quoteShape (Distance.distance G es price) (fun q => (q : ℝ)) a = some t)
    (hh : t.height ≤ h) :
    ∃ z ∈ generate G es price a,
      inside z.1.toFinset t.labels.toFinset ∧
      spans (pairs V) z.1.toFinset t.labels.toFinset ∧
      routed G z.1.toFinset (fun j => (z.2 j).toFinset) ∧
      potential Finset.univ (fun e => (price e : ℝ))
        (tags z.1.toFinset (fun j => (z.2 j).toFinset)) ≤
      (∑ j ∈ Finset.range h, (1 / 2 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * t.cost := by
  obtain ⟨_, s, hs, xs, hi, hspan, hr, _, _, _, hload, hdepth, hc⟩ := Analysis.build hp h a hq
  refine ⟨(s.links, s.paths), List.mem_map.mpr ⟨s, hs, rfl⟩, hi, hspan, hr, ?_⟩
  have hp' (e : E) : (0 : ℝ) ≤ price e := Rat.cast_nonneg.mpr (hp e)
  calc
    _ ≤ ∑ e : E, (price e : ℝ) * H (Analysis.slots e xs) :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (H_mono (hload e)) (hp' e)
    _ ≤ Analysis.charge h (fun e => (price e : ℝ)) xs :=
      Analysis.slots_charge h _ hp' xs (fun c hm => (hdepth c hm).trans hh)
    _ ≤ _ := hc

end KSum.Anchor
