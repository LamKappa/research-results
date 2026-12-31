import KSum.Relaxation

/- A global minimum over finite routed states supplies a simultaneous
   exchange inequality. This existence argument does not implement a
   polynomial-time search. The loads here count users of physical edge IDs. -/
namespace KSum
open scoped BigOperators

theorem H_subadd (m n : ℕ) : H (m+n) ≤ H m + H n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 1 / ((m + n + 1 : ℕ) : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (Nat.le_add_left n m))
    simpa only [Nat.add_succ, H_succ, add_assoc] using add_le_add ih h

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- Connect each pair of terminals already joined in the physical solution.
Trimming this pool to rank leaves a routed abstract forest. -/
private theorem seed (G : Network V E) (T : Finset V) (k : ℕ)
    (hk : k ≤ T.card) (opt : Finset E) (ho : Physical.Quota G opt T k) :
    ∃ S : Finset (V × V), Physical.Forest (pairs V) S ∧ inside S T ∧
      S.card = T.card - k ∧ routed G S (fun _ => opt) := by
  classical
  let pool := (T ×ˢ T).filter (fun j => Physical.Reach G opt j.1 j.2)
  have hEnds : inside pool T := fun _ hj => Finset.mem_product.mp (Finset.mem_filter.mp hj).1
  have hRoutes : routed G pool (fun _ => opt) := fun _ hj => (Finset.mem_filter.mp hj).2
  obtain ⟨R, hR, hcount⟩ := ho
  have hq : Physical.Quota (pairs V) pool T k := by
    refine ⟨R, ⟨hR.subset, ?_, ?_⟩, hcount⟩
    · intro t ht
      obtain ⟨r, hr, htr⟩ := hR.covers t ht
      have hj : (t, r) ∈ pool := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ht, hR.subset hr⟩, htr⟩
      exact ⟨r, hr, .tail .refl ⟨(t, r), by simp [Physical.active, hj], Or.inl rfl⟩⟩
    · intro x hx y hy h
      exact hR.separate x hx y hy
        (Physical.lift_witness_reach G (pairs V) (S := pool) hRoutes h)
  obtain ⟨S, hs, hf, hc⟩ :=
    Physical.forest_trim_rank (pairs V) (A := pool) (T := T) hEnds (le_refl k) hk hq
  exact ⟨S, hf, fun j hj => hEnds j (hs hj), hc, fun j hj => hRoutes j (hs hj)⟩

/-- Collect exactly the physical edges charged by at least one witness.
Expansion and trimming certify the lower bound on their total bill. -/
private theorem opt_le_shares [Fintype E] (G : Network V E)
    (price : E → ℝ) (hp : ∀ e, 0 ≤ price e) (T : Finset V) (k : ℕ)
    (hk : k ≤ T.card) (opt : Finset E) (ho : Physical.Optimal G T k price opt)
    (S : Finset (V × V)) (P : V × V → Finset E)
    (hf : Physical.Forest (pairs V) S) (hi : inside S T)
    (hc : S.card = T.card - k) (hr : routed G S P) :
    Physical.bill price opt ≤ ∑ j ∈ S, share Finset.univ price (tags S P) j := by
  obtain ⟨r, hq, hcard⟩ := Physical.forest_card_quota (pairs V) S T hf hi
  have hEq : r = k := by omega
  rw [hEq] at hq
  let used (e : E) : Finset E := if (tags S P e).Nonempty then {e} else ∅
  have lift (j : V × V) (hj : j ∈ S) :
      Physical.Reach G (Finset.univ.biUnion used) j.1 j.2 := by
    apply Physical.reach_mono G _ (hr j hj)
    intro e he
    have hn : (tags S P e).Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, he⟩⟩
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by simp [used, hn]⟩
  have quote (e : E) (_ : e ∈ Finset.univ) :
      Physical.bill price (used e) ≤ if (tags S P e).Nonempty then price e else 0 := by
    by_cases h : (tags S P e).Nonempty <;> simp [Physical.bill, used, h]
  obtain ⟨F, _, hF, hFq, hFb⟩ :=
    Physical.expand_and_recover G (pairs V) S T k hk hq Finset.univ used price hp
      (fun e => if (tags S P e).Nonempty then price e else 0) quote lift
  rw [sum_share Finset.univ price (tags S P) S (fun _ _ => Finset.filter_subset _ _)]
  exact (ho.2.2 F hF hFq).trans hFb

/-- Retiring witnesses first allows their ordered pairs to be inserted
again on different supports. Shared physical edges cost at most the sum
of the two separate harmonic charges. -/
private theorem replace_bound [Fintype E] (price : E → ℝ) (hp : ∀ e, 0 ≤ price e)
    (S D A : Finset (V × V)) (P paths : V × V → Finset E) :
    potential Finset.univ price
        (tags ((S \ D) ∪ A) (fun j => if j ∈ A then paths j else P j)) ≤
      potential Finset.univ price (fun e => tags S P e \ D) +
        potential Finset.univ price (tags A paths) := by
  unfold potential
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  have sub : tags ((S \ D) ∪ A) (fun j => if j ∈ A then paths j else P j) e ⊆
      (tags S P e \ D) ∪ tags A paths e := by
    intro j hj
    obtain ⟨hin, he⟩ := Finset.mem_filter.mp hj
    by_cases ha : j ∈ A
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, by simpa [ha] using he⟩)
    · obtain ⟨hs, hd⟩ := Finset.mem_sdiff.mp ((Finset.mem_union.mp hin).resolve_right ha)
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨hs, by simpa [ha] using he⟩, hd⟩)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((H_mono ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))).trans
      (H_subadd _ _)) (hp e)

/-- The finite family of all feasible routed forests has a minimum-potential
state. Its nonnegative shares pay the optimum, and every feasible exchange
can reclaim at most the insertion cost. -/
theorem min_state [Fintype V] [Fintype E] (G : Network V E)
    (price : E → ℝ) (hp : ∀ e, 0 ≤ price e) (T : Finset V) (k : ℕ)
    (hk : k ≤ T.card) (opt : Finset E) (ho : Physical.Optimal G T k price opt) :
    ∃ (S : Finset (V × V)) (w : V × V → ℝ),
      Physical.Forest (pairs V) S ∧ inside S T ∧ S.card = T.card - k ∧
      (∀ j ∈ S, 0 ≤ w j) ∧ Physical.bill price opt ≤ ∑ j ∈ S, w j ∧
      ∀ (D A : Finset (V × V)) (paths : V × V → Finset E),
        D ⊆ S → Disjoint (S \ D) A →
        Physical.Forest (pairs V) ((S \ D) ∪ A) → inside A T →
        ((S \ D) ∪ A).card = S.card → routed G A paths →
        ∑ j ∈ D, w j ≤ potential Finset.univ price (tags A paths) := by
  classical
  let valid (z : Finset (V × V) × (V × V → Finset E)) :=
    Physical.Forest (pairs V) z.1 ∧ inside z.1 T ∧ z.1.card = T.card - k ∧ routed G z.1 z.2
  let family := Finset.univ.filter valid
  obtain ⟨S₀, h₀⟩ := seed G T k hk opt ho.2.1
  have hn : family.Nonempty :=
    ⟨(S₀, fun _ => opt), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩⟩
  obtain ⟨⟨S, P⟩, hS, hmin⟩ := Finset.exists_min_image family
    (fun z => potential Finset.univ price (tags z.1 z.2)) hn
  obtain ⟨hf, hi, hc, hr⟩ : valid (S,P) := (Finset.mem_filter.mp hS).2
  refine ⟨S, share Finset.univ price (tags S P), hf, hi, hc, ?_,
    opt_le_shares G price hp T k hk opt ho S P hf hi hc hr, ?_⟩
  · intro j _
    unfold share
    apply Finset.sum_nonneg
    intro e _
    split
    · exact div_nonneg (hp e) (Nat.cast_nonneg _)
    · exact le_rfl
  · intro D A paths _ _ hforest hinside hsize hpaths
    let updated (j : V × V) := if j ∈ A then paths j else P j
    have hnext : valid ((S \ D) ∪ A, updated) := by
      refine ⟨hforest, ?_, hsize.trans hc, ?_⟩
      · intro j hj
        rcases Finset.mem_union.mp hj with hj | hj
        · exact hi j (Finset.mem_sdiff.mp hj).1
        · exact hinside j hj
      · intro j hj
        by_cases ha : j ∈ A
        · simpa [updated, ha] using hpaths j ha
        · have hjS := (Finset.mem_sdiff.mp ((Finset.mem_union.mp hj).resolve_right ha)).1
          simpa [updated, ha] using hr j hjS
    have hm : potential Finset.univ price (tags S P) ≤
        potential Finset.univ price (tags ((S \ D) ∪ A) updated) :=
      hmin ((S \ D) ∪ A, updated) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnext⟩)
    have hcost := hm.trans (replace_bound price hp S D A P paths)
    have hdrop := refund_le_potential_drop Finset.univ price (tags S P) D (fun e _ => hp e)
    exact hdrop.trans (sub_le_iff_le_add'.mpr hcost)

end KSum

/- Projecting a routed binary comparison tree onto terminal-pair witnesses.
   Each live route carries a load and, if it leads to the current anchor,
   a reserve for future uses. This keeps the argument local to a fork. -/
namespace KSum
open scoped BigOperators

namespace PriceProof

/-- Harmonic charge with an extra geometric number of uses still to come.
The finite-sum formula avoids any interchange of infinite sums. -/
private noncomputable def reserve (m : ℕ) : ℝ :=
  H m + (2 : ℝ) ^ m * (Real.log 4 -
    ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ))

private theorem reserve_zero : reserve 0 = Real.log 4 := by simp [reserve]

private theorem H_le_reserve (m : ℕ) : H m ≤ reserve m := by
  unfold reserve
  exact le_add_of_nonneg_right
    (mul_nonneg (by positivity) (sub_nonneg.mpr (geometric_harmonic_bound m)))

private theorem reserve_split (m : ℕ) :
    reserve (m + 1) + H (m + 1) = 2 * reserve m := by
  have h : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have hh := congrArg (fun x : ℝ => x / ((m + 1 : ℕ) : ℝ)) h
  unfold reserve
  rw [Finset.sum_range_succ, H_succ, pow_succ]
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

private theorem H_add_bound (m n : ℕ) : H (m + n) ≤ H m + H n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, H_succ, H_succ n, ← add_assoc]
    exact add_le_add ih (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by exact_mod_cast (by omega : n + 1 ≤ m + n + 1)))

variable {V E : Type}

/-- A separate copy of a physical route. The reserve applies exactly to
copies on the path from the current root to the selected terminal. -/
private structure Copy (E : Type) where
  path : Finset E
  load : ℕ
  held : Bool

private noncomputable def charge (price : E → ℝ) : List (Copy E) → ℝ
  | [] => 0
  | c :: cs => Physical.bill price c.path * (if c.held then reserve c.load else H c.load)
      + charge price cs

private def settle (keep : Bool) : List (Copy E) → List (Copy E)
  | [] => []
  | c :: cs =>
    (if c.held then ⟨c.path, c.load + 1, keep⟩ else c) :: settle keep cs

private theorem charge_append (price : E → ℝ) (xs ys : List (Copy E)) :
    charge price (xs ++ ys) = charge price xs + charge price ys := by
  induction xs with
  | nil => simp [charge]
  | cons c xs ih => simp only [List.cons_append, charge, ih, add_assoc]

private theorem charge_split (price : E → ℝ) (xs : List (Copy E)) :
    charge price (settle true xs) + charge price (settle false xs) =
      2 * charge price xs := by
  induction xs with
  | nil => simp [settle, charge]
  | cons c xs ih =>
    have h := congrArg (fun x : ℝ => Physical.bill price c.path * x) (reserve_split c.load)
    cases hb : c.held <;> simp only [settle, charge, hb, Bool.false_eq_true,
      ite_false, ite_true] <;> linarith only [ih, h]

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
private theorem slots_charge [Fintype E] (price : E → ℝ) (hp : ∀ e, 0 ≤ price e)
    (xs : List (Copy E)) :
    (∑ e : E, price e * H (slots e xs)) ≤ charge price xs := by
  induction xs with
  | nil => simp [slots, charge]
  | cons c xs ih =>
    let z := if c.held then reserve c.load else H c.load
    have hz : H c.load ≤ z := by
      unfold z
      split
      · exact H_le_reserve _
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
      _ ≤ charge price (c :: xs) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter, ← Finset.sum_mul, charge]
        exact add_le_add le_rfl ih

private theorem reverse_reach (G : Network V E) {A : Finset E}
    {x y : V} (h : Physical.Reach G A x y) : Physical.Reach G A y x := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    exact Network.compose G (.tail .refl (G.adj_symm step)) ih

variable [DecidableEq V]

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

private def anchored (G : Network V E) (price : E → ℝ) (x : V)
    (K : Finset V) (cost : ℝ) : Prop :=
  ∃ (S : Finset (V × V)) (P : V × V → Finset E) (a : V) (xs : List (Copy E)),
    inside S K ∧ spans (pairs V) S K ∧ routed G S P ∧ a ∈ K ∧
    Physical.Reach G (support xs) x a ∧
    (∀ e, (tags S P e).card ≤ slots e xs) ∧ charge price xs ≤ Real.log 4 * cost

private theorem prefix_route {G : Network V E} {price : E → ℝ} {x y : V}
    {K : Finset V} {cost length : ℝ}
    (ht : anchored G price y K cost) (hr : Normalize.Route G price x y length) :
    anchored G price x K (cost + length) := by
  obtain ⟨S, P, a, xs, hi, hs, hp, ha, hx, hslots, hc⟩ := ht
  obtain ⟨A, hA, hbill⟩ := hr
  refine ⟨S, P, a, ⟨A, 0, true⟩ :: xs, hi, hs, hp, ha, ?_, ?_, ?_⟩
  · simp only [support, ite_true]
    exact Network.compose G
      (Physical.reach_mono G Finset.subset_union_left hA)
      (Physical.reach_mono G Finset.subset_union_right hx)
  · intro e
    simpa [slots] using hslots e
  · simp only [charge, ite_true, reserve_zero]
    rw [mul_add, add_comm, mul_comm (Physical.bill price A)]
    exact add_le_add hc (mul_le_mul_of_nonneg_left hbill log_four_bounds.1)

/-- Route a new witness between both child anchors. Keeping the left
or right anchor has average charge equal to the sum of the old charges. -/
private theorem merge {G : Network V E} {price : E → ℝ} {x : V}
    {K M : Finset V} {c d : ℝ}
    (hl : anchored G price x K c) (hr : anchored G price x M d) :
    anchored G price x (K ∪ M) (c + d) := by
  obtain ⟨S, L, a, xs, his, hss, hrl, ha, hx, hsl, hcl⟩ := hl
  obtain ⟨T, R, b, ys, hit, hst, hrr, hb, hy, hsr, hcr⟩ := hr
  let U := insert (a,b) (S ∪ T)
  let P := gluePaths S L R a b (support xs) (support ys)
  have hu := glue_inside his hit ha hb
  have hs := glue_spans hss hst ha hb
  have hp := glue_routed G hrl hrr hx hy
  have hlower (u v : Bool) (e : E) :
      (tags U P e).card ≤ slots e (settle u xs ++ settle v ys) := by
    rw [slots_append]
    apply (glue_load e S T L R a b (support xs) (support ys)).trans
    have h₁ := hsl e
    have h₂ := hsr e
    have h₃ := slots_settle e u xs
    have h₄ := slots_settle e v ys
    omega
  by_cases left : charge price (settle true xs) + charge price (settle false ys) ≤
      Real.log 4 * (c + d)
  · refine ⟨U, P, a, settle true xs ++ settle false ys, hu, hs, hp,
      Finset.mem_union_left _ ha, ?_, hlower _ _, ?_⟩
    · simpa [support_append, support_settle] using hx
    · rwa [charge_append]
  · refine ⟨U, P, b, settle false xs ++ settle true ys, hu, hs, hp,
      Finset.mem_union_right _ hb, ?_, hlower _ _, ?_⟩
    · simpa [support_append, support_settle] using hy
    · rw [charge_append]
      linarith only [left, charge_split price xs, charge_split price ys, hcl, hcr]

private theorem build (G : Network V E) (price : E → ℝ)
    (t : BTree V) (hr : t.Routed (Normalize.Route G price)) :
    anchored G price t.root t.labels.toFinset t.cost := by
  induction t with
  | tip v =>
    simp only [BTree.root, BTree.labels, BTree.cost, List.toFinset_cons, List.toFinset_nil]
    refine ⟨∅, fun _ => ∅, v, [], ?_, ?_, ?_, Finset.mem_singleton_self _, .refl, ?_, ?_⟩
    · simp [inside]
    · intro x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    · simp [routed]
    · simp [tags, slots]
    · simp [charge]
  | fork v l a r b ihL ihR =>
    obtain ⟨hl, ha, hr, hb⟩ := hr
    rw [BTree.cost, add_assoc _ r.cost, BTree.labels, List.toFinset_append, BTree.root]
    exact merge (prefix_route (ihL hl) ha) (prefix_route (ihR hr) hb)

end PriceProof

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]

/-- Every connected physical column admits a terminal-pair witness pool
with logarithmic harmonic cost, including for shared routes and singleton
columns. No acyclicity of the supplied physical edges is required. -/
theorem column_pool (G : Network V E) (price : E → ℝ)
    (hp : ∀ e, 0 ≤ price e) (K : Finset V) (F : Finset E) (hK : K.Nonempty)
    (hs : spans G F K) :
    ∃ (A : Finset (V × V)) (P : V × V → Finset E),
      inside A K ∧ spans (pairs V) A K ∧ routed G A P ∧
      potential Finset.univ price (tags A P) ≤ Real.log 4 * Physical.bill price F := by
  obtain ⟨x, hx⟩ := hK
  obtain ⟨D, hD, hf, hreach⟩ := Physical.forest_spanning G F
  obtain ⟨t, stem, _, hstem, _, hr, ht, _, labels⟩ :=
    Normalize.rooted_normalization G price hp K D x hf ⟨x, hx, .refl⟩
  have hlabels : t.labels.toFinset = K := by
    ext v
    rw [List.mem_toFinset, labels]
    exact ⟨And.left, fun hv => ⟨hv, (hreach x v).mpr (hs x hx v hv)⟩⟩
  have hbuild := PriceProof.build G price t hr
  rw [hlabels] at hbuild
  obtain ⟨A, P, _, xs, hi, ha, hpA, _, _, hslots, hc⟩ := hbuild
  refine ⟨A, P, hi, ha, hpA, ?_⟩
  have hsub : Physical.bill price D ≤ Physical.bill price F :=
    Finset.sum_le_sum_of_subset_of_nonneg hD (fun e _ _ => hp e)
  calc
    _ ≤ ∑ e : E, price e * H (PriceProof.slots e xs) :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (H_mono (hslots e)) (hp e)
    _ ≤ PriceProof.charge price xs := PriceProof.slots_charge price hp xs
    _ ≤ Real.log 4 * t.cost := hc
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (((le_add_of_nonneg_left hstem).trans ht).trans hsub) log_four_bounds.1

end KSum

namespace KSum

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]

omit [DecidableEq V] in
theorem restrict_uses (price : E → ℝ) (hp : ∀ e, 0 ≤ price e)
    (P : V × V → Finset E) {A B : Finset (V × V)} (h : B ⊆ A) :
    potential Finset.univ price (tags B P) ≤ potential Finset.univ price (tags A P) := by
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (hp e)
  exact H_mono (Finset.card_le_card (Finset.filter_subset_filter _ h))

/-- A short dual with value at least OPT / log 4. For K2 only, minimize
    physical potential over a finite family. This step is not efficient. -/
theorem k2_chain [Fintype V] (G : Network V E)
    (price : E → ℝ) (hp : ∀ e, 0 ≤ price e) (T : Finset V) (k : ℕ)
    (hk : k ≤ T.card) (opt : Finset E) (ho : Physical.Optimal G T k price opt) :
    ∃ (levels : Finset ℝ) (row : ℝ → V → V) (y : ℝ → ℝ),
      levels.card ≤ T.card - k ∧
      (∀ t u, t ≤ u → refines T (row t) (row u)) ∧
      dual G T k price levels row y ∧
      Physical.bill price opt ≤ Real.log 4 * dualValue T k levels row y := by
  obtain ⟨S,w,hf,hi,hc,hw,hopt,minimal⟩ := min_state G price hp T k hk opt ho
  let U := S.image w
  let y (t : ℝ) := width U t / Real.log 4
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have scale (z : ℝ → ℝ) :
      Real.log 4 * (∑ t ∈ U, y t * z t) = ∑ t ∈ U, width U t * z t := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by
      rw [← mul_assoc, show Real.log 4 * y t = width U t from
        mul_div_cancel₀ _ hlog.ne']
  refine ⟨U, cut S w, y, Finset.card_image_le.trans_eq hc,
    fun _ _ ht => cut_refines S w T ht, ⟨?_,?_⟩, ?_⟩
  · intro t ht
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
    exact div_nonneg (width_nonneg U (hw j hj)) hlog.le
  · intro K hcol
    obtain ⟨hk',hsize,_⟩ := (mem_columns G T).mp hcol
    have hn : K.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨F,hs,he,_⟩ := columnCost_spec G T price hcol
    obtain ⟨A,P,ia,ha,hr,hprice⟩ := column_pool G price hp K F hn hs
    obtain ⟨D,B,hD,hB,hd,hz,ht,_,hrefund⟩ :=
      refund_exact T K k S A w hk' hn hf hi hc ia ha
    have ib : inside B T := fun j hj => ⟨hk' (ia j (hB hj)).1,hk' (ia j (hB hj)).2⟩
    have rb : routed G B P := fun j hj => hr j (hB hj)
    apply le_of_mul_le_mul_left _ hlog
    calc
      _ = ∑ j ∈ D, w j := (scale
        (fun t => (contribution T k (cut S w t) K : ℝ))).trans hrefund
      _ ≤ _ := minimal D B P hD hd hz ib ht rb
      _ ≤ _ := restrict_uses price hp P hB
      _ ≤ _ := hprice.trans_eq (congrArg (Real.log 4 * ·) he)
  · unfold dualValue
    rw [scale]
    exact hopt.trans_eq (demand_total T k S w hf hi hc).symm

/-- K2 for every feasible input, including zero optimum and k = |T|.
    The LP includes all connected terminal sets at their exact physical
    Steiner costs, with capped partition rows and no total rank row. -/
theorem K2 [Fintype V] (G : Network V E)
    (price : E → ℝ) (hp : ∀ e, 0 ≤ price e) (T : Finset V) (k : ℕ)
    (hk : k ≤ T.card)
    (feas : ∃ F, Physical.Forest G F ∧ Physical.Quota G F T k) :
    ∃ opt : Finset E, Physical.Optimal G T k price opt ∧
      lp G T k price ≤ Physical.bill price opt ∧
      Physical.bill price opt ≤ Real.log 4 * lp G T k price := by
  obtain ⟨F,hF⟩ := Physical.optimal_exists G price feas
  obtain ⟨U,row,y,_,_,hy,hval⟩ := k2_chain G price hp T k hk F hF
  exact ⟨F,hF,lp_le_forest G T k price hp F hF.1 hF.2.1,
    hval.trans (mul_le_mul_of_nonneg_left (dual_le_lp G T k price U row y hp feas hy)
      log_four_bounds.1)⟩

theorem K2_for_optimum [Fintype V] (G : Network V E)
    (price : E → ℝ) (hp : ∀ e, 0 ≤ price e) (T : Finset V) (k : ℕ)
    (hk : k ≤ T.card) (opt : Finset E) (ho : Physical.Optimal G T k price opt) :
    Physical.bill price opt ≤ Real.log 4 * lp G T k price := by
  obtain ⟨F,hF,_,h⟩ := K2 G price hp T k hk ⟨opt,ho.1,ho.2.1⟩
  exact (ho.2.2 F hF.1 hF.2.1).trans h

theorem K2_rational [Fintype V] (G : Network V E)
    (price : E → ℚ) (hp : ∀ e, 0 ≤ price e) (T : Finset V) (k : ℕ)
    (hk : k ≤ T.card)
    (feas : ∃ F, Physical.Forest G F ∧ Physical.Quota G F T k) :
    ∃ opt : Finset E, Physical.Optimal G T k (fun e => (price e : ℝ)) opt ∧
      lp G T k (fun e => (price e : ℝ)) ≤ Physical.bill (fun e => (price e : ℝ)) opt ∧
      Physical.bill (fun e => (price e : ℝ)) opt ≤
        Real.log 4 * lp G T k (fun e => (price e : ℝ)) := by
  exact K2 G (fun e => (price e : ℝ)) (fun e => by exact_mod_cast hp e) T k hk feas

end KSum

/- Attainment for the full partition LP, including zero-price columns.
   No boundedness of the original feasible region is assumed. -/
namespace KSum
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E) (T : Finset V) (k : ℕ) (price : E → ℝ)

def box (T : Finset V) (k : ℕ) : Set (Finset V → ℝ) :=
  Set.Icc 0 (fun _ => ((T.card-k:ℕ) : ℝ))

theorem bounded_primal (hp : ∀ e, 0 ≤ price e) {x : Finset V → ℝ}
    (hx : primal G T k x) :
    ∃ y ∈ box T k, primal G T k y ∧ objective G T price y ≤ objective G T price x := by
  classical
  let s : ℝ := ↑(T.card-k : ℕ)
  let y := fun K => min (max (x K) 0) s
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hn (K) : 0 ≤ y K := le_min (le_max_right _ _) hs
  have he (K) (hK : K ∈ columns G T) : y K = min (x K) s := by
    unfold y
    rw [max_eq_left (hx.1 _ hK)]
  refine ⟨y, ⟨hn,fun _ => min_le_right _ _⟩,⟨fun K _ => hn K,?_⟩,?_⟩
  · intro p
    let c (K : Finset V) := contribution T k p K
    by_cases h : ∀ K ∈ columns G T, c K ≠ 0 → x K ≤ s
    · refine (hx.2 p).trans_eq (Finset.sum_congr rfl fun K hK => ?_)
      rw [he K hK]
      by_cases hc : contribution T k p K = 0
      · simp only [hc,Nat.cast_zero,mul_zero]
      · rw [min_eq_left (h K hK hc)]
    · push Not at h
      obtain ⟨K,hK,hc,hgt⟩ := h
      have hd : demand T k p ≤ T.card-k :=
        Nat.sub_le_sub_right (show parts T p ≤ T.card from Finset.card_image_le) _
      have h1 : (1:ℝ) ≤ (c K:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
      have eq : y K = s := (he K hK).trans (min_eq_right hgt.le)
      calc
        _ ≤ s := Nat.cast_le.mpr hd
        _ ≤ y K * (c K : ℝ) := by rw [eq]; exact le_mul_of_one_le_right hs h1
        _ ≤ _ := Finset.single_le_sum (f := fun A => y A * (c A:ℝ))
          (fun A _ => mul_nonneg (hn A) (Nat.cast_nonneg _)) hK
  · refine Finset.sum_le_sum fun K hK => ?_
    obtain ⟨F,_,hF,_⟩ := columnCost_spec G T price hK
    rw [he K hK,← hF]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg (fun e _ => hp e))

omit [Fintype E] in
theorem primal_compact :
    IsCompact (box T k ∩ {x | primal G T k x}) := by
  classical
  let R (p : V → V) : Set (Finset V → ℝ) := {x |
    (demand T k p:ℝ) ≤ ∑ K ∈ columns G T, x K * (contribution T k p K:ℝ)}
  have he : box T k ∩ {x | primal G T k x} = box T k ∩ ⋂ p, R p := by
    ext x
    change (x ∈ box T k ∧ primal G T k x) ↔ (x ∈ box T k ∧ x ∈ ⋂ p, R p)
    rw [Set.mem_iInter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun K _ => h.1.1 K,h.2⟩⟩
  rw [he]
  apply (show IsCompact (box T k) from isCompact_Icc).inter_right
  apply isClosed_iInter
  intro p
  exact isClosed_le continuous_const (continuous_finsetSum _
    fun K _ => (continuous_apply K).mul continuous_const)

theorem lp_minimum (hp : ∀ e, 0 ≤ price e)
    (feas : ∃ F, Physical.Forest G F ∧ Physical.Quota G F T k) :
    IsLeast (values G T k price) (lp G T k price) := by
  obtain ⟨_,x,hx,_⟩ := values_nonempty G T k price hp feas
  obtain ⟨z,hz,hp',_⟩ := bounded_primal G T k price hp hx
  have hc : Continuous (objective G T price) := continuous_finsetSum _
    fun K _ => (continuous_apply K).mul continuous_const
  obtain ⟨y,hy,hm⟩ := (primal_compact G T k).exists_isMinOn ⟨z,hz,hp'⟩ hc.continuousOn
  have least : IsLeast (values G T k price) (objective G T price y) := by
    refine ⟨⟨y,hy.2,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨v,hv,hv',hle⟩ := bounded_primal G T k price hp hu
    exact (hm (show v ∈ box T k ∩ {x | primal G T k x} from ⟨hv,hv'⟩)).trans hle
  rw [lp,least.csInf_eq]
  exact least

/-- Both objective values are realized. The integer restriction and the
    physical optimum agree, and the gap refers to the actual minimum LP. -/
theorem minimum_gap [Fintype V] (hp : ∀ e, 0 ≤ price e)
    (feas : ∃ F, Physical.Forest G F ∧ Physical.Quota G F T k) :
    ∃ (F : Finset E) (x : Finset V → ℝ), Physical.Optimal G T k price F ∧
      primal G T k x ∧ objective G T price x = lp G T k price ∧
      IsLeast {q | ∃ z : Finset V → ℝ, primal G T k z ∧
        (∀ K ∈ columns G T, ∃ n : ℕ, z K = n) ∧ objective G T price z = q}
        (Physical.bill price F) ∧
      lp G T k price ≤ Physical.bill price F ∧
      Physical.bill price F ≤ Real.log 4 * lp G T k price := by
  have hk : k ≤ T.card := by
    obtain ⟨_,_,R,hR,rfl⟩ := feas
    exact Finset.card_le_card hR.subset
  obtain ⟨F,hF,hlo,hhi⟩ := K2 G price hp T k hk feas
  obtain ⟨x,hx,he⟩ := (lp_minimum G T k price hp feas).1
  exact ⟨F,x,hF,hx,he,integral_optimum G T k price hp hk F hF,hlo,hhi⟩

end KSum
