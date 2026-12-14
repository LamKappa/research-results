import KSum.Truncation
import KSum.Gap
import KSum.Coloring

/- One executable local exchange for K1. Scores, harmonic numbers and
   comparisons are rational. The real-valued proof uses the same returned
   state and the actual retained and newly accepted edge lists. -/
namespace KSum.Move

abbrev State (V E : Type) := List (V × V) × ((V × V) → List E)

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- Validity only constrains active witnesses. -/
def valid (G : Network V E) (T : Finset V) (k : ℕ) (z : State V E) : Prop :=
  Physical.Forest (pairs V) z.1.toFinset ∧ inside z.1.toFinset T ∧
    z.1.toFinset.card = T.card - k ∧
    routed G z.1.toFinset (fun j => (z.2 j).toFinset)

def harmonic : ℕ → ℚ
  | 0 => 0
  | n+1 => harmonic n + 1 / ((n+1 : ℕ) : ℚ)

theorem harmonic_cast (n : ℕ) : (harmonic n : ℝ) = H n := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    rw [harmonic, H_succ, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, ih]

/-- Eliminate duplicate physical IDs before summation. The number of
    users counts distinct active ordered pairs, once per physical edge. -/
def shares (es : List E) (price : E → ℚ) (z : State V E) (j : V × V) : ℚ :=
  let users := tags z.1.toFinset (fun i => (z.2 i).toFinset)
  ∑ e ∈ es.toFinset, if j ∈ users e then price e / ((users e).card : ℚ) else 0

def energy (es : List E) (price : E → ℚ) (z : State V E) : ℚ :=
  let users := tags z.1.toFinset (fun i => (z.2 i).toFinset)
  ∑ e ∈ es.toFinset, price e * harmonic (users e).card

theorem shares_cast [Fintype E] (es : List E) (price : E → ℚ) (z : State V E)
    (j : V × V) (hE : ∀ e, e ∈ es) :
    (shares es price z j : ℝ) = share Finset.univ (fun e => (price e : ℝ))
      (tags z.1.toFinset (fun i => (z.2 i).toFinset)) j := by
  have all : es.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr (fun e => List.mem_toFinset.mpr (hE e))
  simp only [shares, share, all, Rat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro e _
  split <;> simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_zero]

theorem energy_cast [Fintype E] (es : List E) (price : E → ℚ) (z : State V E)
    (hE : ∀ e, e ∈ es) :
    (energy es price z : ℝ) = potential Finset.univ (fun e => (price e : ℝ))
      (tags z.1.toFinset (fun j => (z.2 j).toFinset)) := by
  have all : es.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr (fun e => List.mem_toFinset.mpr (hE e))
  simp only [energy, potential, all, Rat.cast_sum, Rat.cast_mul, harmonic_cast]

theorem shares_nonneg (es : List E) (price : E → ℚ) (z : State V E) (j : V × V)
    (hp : ∀ e, 0 ≤ price e) : 0 ≤ shares es price z j := by
  unfold shares
  refine Finset.sum_nonneg ?_
  intro e _
  split
  · exact div_nonneg (hp e) (Nat.cast_nonneg _)
  · exact le_rfl

theorem energy_nonneg (es : List E) (price : E → ℚ) (z : State V E)
    (hp : ∀ e, 0 ≤ price e) : 0 ≤ energy es price z := by
  unfold energy
  refine Finset.sum_nonneg ?_
  intro e _
  exact mul_nonneg (hp e) (Rat.cast_nonneg (K := ℝ) |>.mp
    (by rw [harmonic_cast]; exact H_nonneg _))

/-- Test endpoint membership and physical reachability on each offered
    support. Cycles, loops and repeated offers are allowed at this stage. -/
def allowed (G : Network V E) (T : Finset V) (u : State V E) : Bool :=
  u.1.all (fun j =>
    let m := Kruskal.mergers G (u.2 j)
    decide (j.1 ∈ T ∧ j.2 ∈ T) && decide (Kruskal.label m j.1 = Kruskal.label m j.2))

theorem allowed_iff (G : Network V E) (T : Finset V) (u : State V E) :
    allowed G T u = true ↔ inside u.1.toFinset T ∧
      routed G u.1.toFinset (fun j => (u.2 j).toFinset) := by
  simp only [allowed, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Kruskal.label_eq,
    inside, routed, List.mem_toFinset]
  exact ⟨fun h => ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩,
    fun ⟨hi,hr⟩ j hj => ⟨hi j hj, hr j hj⟩⟩

/-- Materialize the finite table of current routes. Inactive queries
    return the empty list without retaining earlier states. -/
private def lookup : List ((V × V) × List E) → (V × V) → List E
  | [], _ => []
  | (i, p) :: rows, j => if i = j then p else lookup rows j

omit [DecidableEq E] in
private theorem lookup_map (keys : List (V × V)) (p : V × V → List E) (j : V × V) :
    lookup (keys.map (fun i => (i, p i))) j = if j ∈ keys then p j else [] := by
  induction keys with
  | nil => simp [lookup]
  | cons i keys ih =>
    by_cases h : i = j
    · subst i
      simp [lookup]
    · simp [lookup, h, Ne.symm h, ih]

/-- Retained old routes survive. An ID added as new always gets the new
    route, even if the same ordered pair was present in the old state. -/
def install (z u : State V E) (R B : List (V × V)) : State V E :=
  let keys := (R ++ B).dedup
  let rows := keys.map (fun i => (i, (if i ∈ B.toFinset then u.2 i else z.2 i).dedup))
  (keys, lookup rows)

theorem install_set (z u : State V E) (R B : List (V × V)) :
    (install z u R B).1.toFinset = R.toFinset ∪ B.toFinset := by
  simp only [install, List.toFinset_dedup, List.toFinset_append]

theorem install_route (z u : State V E) (R B : List (V × V)) (j : V × V)
    (hj : j ∈ R.toFinset ∪ B.toFinset) :
    ((install z u R B).2 j).toFinset = if j ∈ B.toFinset then (u.2 j).toFinset
      else (z.2 j).toFinset := by
  have h : j ∈ (R ++ B).dedup := by simpa using hj
  change (lookup _ j).toFinset = _
  rw [lookup_map, ite_eq_left h, List.toFinset_dedup]
  split <;> rfl

theorem install_sizes (z u : State V E) (R B : List (V × V)) :
    (install z u R B).1.Nodup ∧ ∀ j, ((install z u R B).2 j).Nodup := by
  refine ⟨List.nodup_dedup _, ?_⟩
  intro j
  change (lookup _ j).Nodup
  rw [lookup_map]
  split
  · exact List.nodup_dedup _
  · exact List.nodup_nil

/-- Retained and accepted lists used by the implementation. -/
def pick (es : List E) (price : E → ℚ) (T : Finset V) (k : ℕ) (z u : State V E) :=
  Kruskal.exchange (pairs V) (T.card - k) z.1 u.1 (shares es price z)

/-- Proposed retirements before the validity check in step. -/
def retired (es : List E) (price : E → ℚ) (T : Finset V) (k : ℕ) (z u : State V E) :=
  z.1.toFinset \ (pick es price T k z u).1.toFinset

/-- The program proposes one move. Profitability and the stopping rule
    are separate decisions by the caller. An invalid offer leaves z intact. -/
def step (G : Network V E) (es : List E) (price : E → ℚ)
    (T : Finset V) (k : ℕ) (z u : State V E) : State V E :=
  if allowed G T u then
    let chosen := pick es price T k z u
    install z u chosen.1 chosen.2
  else z

/-- Prefix optimality for the exact lists used by step. In particular a
    real cut is downward closed under the program's rational comparison. -/
private theorem pick_spec (G : Network V E) (es : List E) (price : E → ℚ)
    (T : Finset V) (k : ℕ) (z u : State V E) (hz : valid G T k z) (iu : inside u.1.toFinset T) :
    let chosen := pick es price T k z u
    let R := chosen.1.toFinset
    let B := chosen.2.toFinset
    let S := z.1.toFinset
    let w := fun j => (shares es price z j : ℝ)
    R ⊆ S ∧ B ⊆ u.1.toFinset ∧ Disjoint R B ∧
      Physical.Forest (pairs V) (R ∪ B) ∧ (R ∪ B).card = S.card ∧
      ∀ t : ℝ, let Z := light R w t ∪ B
               Z.card = S.card ∨ ∀ x y, Physical.Reach (pairs V) (light S w t ∪ u.1.toFinset) x y →
                 Physical.Reach (pairs V) Z x y := by
  obtain ⟨hf, hi, hc, _⟩ := hz
  obtain ⟨hs, hb, hd, hf', _, ht⟩ :=
    Kruskal.exchange_spec (pairs V) (T.card - k) z.1 u.1 (shares es price z)
  have heq := Kruskal.exchange_saturates (pairs V) (T.card - k) z.1 u.1
    (shares es price z) T z.1.toFinset
    (fun j hj => (Finset.mem_union.mp hj).elim (hi j) (iu j))
    Finset.subset_union_left hf hc.ge
  refine ⟨hs, hb, hd, hf', heq.trans hc.symm, ?_⟩
  intro t
  have h := ht (fun j => (shares es price z j : ℝ) < t)
    (fun _ _ h h' => lt_of_le_of_lt (Rat.cast_le.mpr h) h')
  exact h.imp (fun a => a.trans hc.symm) id

theorem step_valid (G : Network V E) (es : List E) (price : E → ℚ)
    (T : Finset V) (k : ℕ) (z u : State V E) (hz : valid G T k z) :
    valid G T k (step G es price T k z u) := by
  unfold step
  split
  · rename_i hu
    obtain ⟨iu, ru⟩ := (allowed_iff G T u).mp hu
    obtain ⟨hs, hb, _, hf, hc, _⟩ := pick_spec G es price T k z u hz iu
    obtain ⟨_, hi, hcard, hr⟩ := hz
    let a := pick es price T k z u
    change valid G T k (install z u a.1 a.2)
    unfold valid
    rw [install_set]
    refine ⟨hf, ?_, hc.trans hcard, ?_⟩
    · intro j hj
      exact (Finset.mem_union.mp hj).elim (fun h => hi j (hs h)) (fun h => iu j (hb h))
    · intro j hj
      dsimp only
      rw [install_route z u a.1 a.2 j hj]
      split
      · rename_i h
        exact ru j (hb h)
      · rename_i h
        exact hr j (hs ((Finset.mem_union.mp hj).resolve_right h))
  · exact hz

theorem step_nodup (G : Network V E) (es : List E) (price : E → ℚ)
    (T : Finset V) (k : ℕ) (z u : State V E) (hn : z.1.Nodup) :
    (step G es price T k z u).1.Nodup := by
  unfold step
  split
  · exact (install_sizes _ _ _ _).1
  · exact hn

/-- Exact refund counts for the retired witnesses, at all real cuts.
    No assumption of distinct prices or disjoint old and offered IDs. -/
theorem retired_counts (G : Network V E) (es : List E) (price : E → ℚ)
    (T : Finset V) (k : ℕ) (z u : State V E) (K : Finset V) (hz : valid G T k z)
    (hk : K ⊆ T) (hne : K.Nonempty) (ia : inside u.1.toFinset K)
    (ha : spans (pairs V) u.1.toFinset K) :
    let S := z.1.toFinset
    let w := fun j => (shares es price z j : ℝ)
    ∀ t : ℝ, (retired es price T k z u \ light S w t).card =
      contribution T k (cut S w t) K := by
  let S := z.1.toFinset
  let w := fun j => (shares es price z j : ℝ)
  let R := (pick es price T k z u).1.toFinset
  let B := (pick es price T k z u).2.toFinset
  let D := retired es price T k z u
  have iu : inside u.1.toFinset T := fun j hj => ⟨hk (ia j hj).1, hk (ia j hj).2⟩
  obtain ⟨hs, hb, hd, hf', hc', ht⟩ := pick_spec G es price T k z u hz iu
  obtain ⟨hf, hi, hc, _⟩ := hz
  have heq : S \ D = R := Finset.sdiff_sdiff_eq_self hs
  dsimp only
  intro t
  have hlight : light S w t \ D = light R w t := by
    rw [← heq]
    ext j
    simp only [light, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  refine heavy_exact T K k S u.1.toFinset D B (light S w t) (cut S w t)
    hk hne hf hi hc ia ha Finset.sdiff_subset hb ?_ ?_ ?_ (Finset.filter_subset _ _)
    (cut_induces S w t) ?_
  · rw [heq]
    exact hd
  · rw [heq]
    exact hf'
  · rw [heq]
    exact hc'
  · rw [hlight]
    exact ht t

/-- On each physical edge the new load is at most the number of surviving
    old users plus the number of offered users. Shared supports may occur
    in both terms, so harmonic subadditivity is needed here. -/
private theorem install_bound [Fintype E] (price : E → ℝ) (hp : ∀ e, 0 ≤ price e)
    (z u : State V E) (R B : List (V × V)) (hr : R.toFinset ⊆ z.1.toFinset)
    (hb : B.toFinset ⊆ u.1.toFinset) :
    let D := z.1.toFinset \ R.toFinset
    let z' := install z u R B
    potential Finset.univ price (tags z'.1.toFinset (fun j => (z'.2 j).toFinset)) ≤
      potential Finset.univ price
        (fun e => tags z.1.toFinset (fun j => (z.2 j).toFinset) e \ D) +
      potential Finset.univ price (tags u.1.toFinset (fun j => (u.2 j).toFinset)) := by
  let D := z.1.toFinset \ R.toFinset
  let z' := install z u R B
  let users (s : State V E) := tags s.1.toFinset (fun j => (s.2 j).toFinset)
  dsimp only [potential]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro e _
  have sub : users z' e ⊆ (users z e \ D) ∪ users u e := by
    intro j hj
    obtain ⟨hin, he⟩ := Finset.mem_filter.mp hj
    change j ∈ (install z u R B).1.toFinset at hin
    rw [install_set] at hin
    change e ∈ ((install z u R B).2 j).toFinset at he
    rw [install_route z u R B j hin] at he
    split at he
    · rename_i h
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb h, he⟩)
    · rename_i h
      have hkeep := (Finset.mem_union.mp hin).resolve_right h
      have hn : j ∉ D := fun h' => (Finset.mem_sdiff.mp h').2 hkeep
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨hr hkeep, he⟩, hn⟩)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((H_mono ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))).trans
      (H_subadd _ _)) (hp e)

/-- The gain estimate is valid before any test for a profitable move.
    The full offered potential is an upper bound even when only a proper
    subset of the new edges survives the graphic scan. -/
theorem step_drop [Fintype E] (G : Network V E)
    (es : List E) (price : E → ℚ) (T : Finset V) (k : ℕ) (z u : State V E)
    (hE : ∀ e, e ∈ es) (hp : ∀ e, 0 ≤ price e)
    (hz : valid G T k z) (iu : inside u.1.toFinset T)
    (ru : routed G u.1.toFinset (fun j => (u.2 j).toFinset)) :
    (∑ j ∈ retired es price T k z u, (shares es price z j : ℝ)) -
        potential Finset.univ (fun e => (price e : ℝ))
          (tags u.1.toFinset (fun j => (u.2 j).toFinset)) ≤
      (energy es price z : ℝ) - (energy es price (step G es price T k z u) : ℝ) := by
  let p := fun e => (price e : ℝ)
  have hpn : ∀ e, 0 ≤ p e := fun e => Rat.cast_nonneg.mpr (hp e)
  let a := pick es price T k z u
  let D := retired es price T k z u
  let users := tags z.1.toFinset (fun j => (z.2 j).toFinset)
  obtain ⟨hr, hb, _⟩ := pick_spec G es price T k z u hz iu
  have hs : step G es price T k z u = install z u a.1 a.2 := by
    rw [step, ite_eq_left ((allowed_iff G T u).mpr ⟨iu, ru⟩)]
  have heq : (∑ j ∈ D, (shares es price z j : ℝ)) =
      ∑ j ∈ D, share Finset.univ p users j :=
    Finset.sum_congr rfl (fun j _ => shares_cast es price z j hE)
  have hd := refund_le_potential_drop Finset.univ p users D (fun e _ => hpn e)
  have hbnd := install_bound p hpn z u a.1 a.2 hr hb
  rw [hs, energy_cast es price z hE, energy_cast es price _ hE, heq]
  change potential Finset.univ p (tags (install z u a.1 a.2).1.toFinset
      (fun j => ((install z u a.1 a.2).2 j).toFinset)) ≤
    potential Finset.univ p (fun e => users e \ D) +
      potential Finset.univ p (tags u.1.toFinset (fun j => (u.2 j).toFinset)) at hbnd
  exact sub_le_sub_right hd _ |>.trans (by
    rw [sub_sub]
    exact sub_le_sub_left hbnd _)

/-- One and the same set of retirements witnesses all threshold equalities
    and the actual energy change. The function retired computes this set. -/
theorem step_spec [Fintype E] (G : Network V E)
    (es : List E) (price : E → ℚ) (T : Finset V) (k : ℕ) (z u : State V E) (K : Finset V)
    (hE : ∀ e, e ∈ es) (hp : ∀ e, 0 ≤ price e)
    (hz : valid G T k z) (hk : K ⊆ T) (hne : K.Nonempty)
    (ia : inside u.1.toFinset K) (ha : spans (pairs V) u.1.toFinset K)
    (ru : routed G u.1.toFinset (fun j => (u.2 j).toFinset)) :
    ∃ D ⊆ z.1.toFinset,
      (∀ t : ℝ, (D \ light z.1.toFinset (fun j => (shares es price z j : ℝ)) t).card =
        contribution T k (cut z.1.toFinset (fun j => (shares es price z j : ℝ)) t) K) ∧
      (∑ j ∈ D, (shares es price z j : ℝ)) -
        potential Finset.univ (fun e => (price e : ℝ))
          (tags u.1.toFinset (fun j => (u.2 j).toFinset)) ≤
        (energy es price z : ℝ) - (energy es price (step G es price T k z u) : ℝ) := by
  have iu : inside u.1.toFinset T := fun j hj => ⟨hk (ia j hj).1, hk (ia j hj).2⟩
  exact ⟨retired es price T k z u, Finset.sdiff_subset,
    retired_counts G es price T k z u K hz hk hne ia ha,
    step_drop G es price T k z u hE hp hz iu ru⟩

/-- Integrated price of a connected offered set, in the form used at a
    stopping state. No stationarity or profit assumption is needed. -/
theorem step_layer [Fintype E] (G : Network V E)
    (es : List E) (price : E → ℚ) (T : Finset V) (k : ℕ) (z u : State V E) (K : Finset V)
    (hE : ∀ e, e ∈ es) (hp : ∀ e, 0 ≤ price e)
    (hz : valid G T k z) (hk : K ⊆ T) (hne : K.Nonempty)
    (ia : inside u.1.toFinset K) (ha : spans (pairs V) u.1.toFinset K)
    (ru : routed G u.1.toFinset (fun j => (u.2 j).toFinset)) :
    let S := z.1.toFinset
    let w := fun j => (shares es price z j : ℝ)
    (∑ t ∈ S.image w, width (S.image w) t * (contribution T k (cut S w t) K : ℝ)) ≤
      (energy es price u : ℝ) +
        ((energy es price z : ℝ) - (energy es price (step G es price T k z u) : ℝ)) := by
  let S := z.1.toFinset
  let w := fun j => (shares es price z j : ℝ)
  obtain ⟨D, hd, he, hb⟩ := step_spec G es price T k z u K hE hp hz hk hne ia ha ru
  have hsum : (∑ t ∈ S.image w, width (S.image w) t * (contribution T k (cut S w t) K : ℝ)) =
      ∑ j ∈ D, w j := by
    rw [← layer_sum S w D hd]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← he t]
  dsimp only
  rw [hsum, energy_cast es price u hE]
  exact sub_le_iff_le_add'.mp hb

/-- For a complete physical ID list, the sum of the shares equals the union
    bill before trimming and is at most the current energy. -/
theorem shares_le_energy [Fintype E] (es : List E) (price : E → ℚ) (z : State V E)
    (hE : ∀ e, e ∈ es) (hp : ∀ e, 0 ≤ price e) :
    (∑ j ∈ z.1.toFinset, (shares es price z j : ℝ)) ≤ (energy es price z : ℝ) := by
  let users := tags z.1.toFinset (fun j => (z.2 j).toFinset)
  let p := fun e => (price e : ℝ)
  have heq : (∑ j ∈ z.1.toFinset, (shares es price z j : ℝ)) =
      ∑ j ∈ z.1.toFinset, share Finset.univ p users j :=
    Finset.sum_congr rfl (fun j _ => shares_cast es price z j hE)
  rw [heq, sum_share Finset.univ p users z.1.toFinset (fun _ _ => Finset.filter_subset _ _),
    energy_cast es price z hE]
  exact billed_le_potential _ _ _ (fun e _ => Rat.cast_nonneg.mpr (hp e))

/-- Actual expansion and trimming certify the lower bound needed in the
    stopping analysis. -/
theorem bill_le_shares [Fintype E] (G : Network V E)
    (es : List E) (price : E → ℚ) (T : Finset V) (k : ℕ) (z : State V E)
    (hE : ∀ e, e ∈ es) (hp : ∀ e, 0 ≤ price e) (hk : k ≤ T.card)
    (hz : valid G T k z) (opt : Finset E)
    (ho : Physical.Optimal G T k (fun e => (price e : ℝ)) opt) :
    Physical.bill (fun e => (price e : ℝ)) opt ≤
      ∑ j ∈ z.1.toFinset, (shares es price z j : ℝ) := by
  obtain ⟨hf, hi, hc, hr⟩ := hz
  obtain ⟨F, he, hF⟩ := Decode.expand_complete G T k z.1 z.2 hk hf hi hc hr
  have hb := Decode.expand_share G he Finset.univ (fun e => (price e : ℝ))
    (Finset.subset_univ _) (fun e _ => Rat.cast_nonneg.mpr (hp e))
  refine ((ho.2.2 F.toFinset hF.forest hF.quota).trans hb).trans_eq ?_
  exact Finset.sum_congr rfl (fun j _ => (shares_cast es price z j hE).symm)

end KSum.Move

/-! One round of K1. The old state is a candidate, and every proposal
    is evaluated against that same state. The score being minimized is
    the actual rational potential of the resulting physical path table. -/

namespace KSum.Best

/-- A stable single-pass minimum with a seed. Equality on states is not
    required. In particular a tie with the seed never triggers a move. -/
def choose {A : Type*} (score : A → ℚ) : A → List A → A
  | b, [] => b
  | b, x :: xs => choose score (if score x < score b then x else b) xs

theorem choose_spec {A : Type*} (score : A → ℚ) (b : A) (xs : List A) :
    (choose score b xs = b ∨ choose score b xs ∈ xs) ∧
    score (choose score b xs) ≤ score b ∧
    ∀ x ∈ xs, score (choose score b xs) ≤ score x := by
  induction xs generalizing b with
  | nil => exact ⟨Or.inl rfl, le_rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | cons x xs ih =>
    rw [choose]
    split
    · rename_i h
      obtain ⟨hm, hle, hu⟩ := ih x
      refine ⟨Or.inr (List.mem_cons.mpr hm), hle.trans h.le, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hle
      · exact hu _ hy
    · rename_i h
      obtain ⟨hm, hle, hu⟩ := ih b
      refine ⟨hm.imp_right (List.mem_cons_of_mem x), hle, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hle.trans (le_of_not_gt h)
      · exact hu _ hy

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable (G : Network V E) (es : List E) (price : E → ℚ)
    (vs ts : List V) (k h : ℕ) (z : Move.State V E)

/-- One old witness supplies the sampled refund scale. Zero is allowed. -/
def rows (j : V × V) (i : Fin (2 ^ h * h)) : V → V :=
  let w := Move.shares es price z
  Cert.part z.1 w (Grid.point (w j) (2 ^ h * h) i)

def offers : List (Move.State V E) :=
  z.1.flatMap fun j =>
    (Colors.menu G es price vs ts h (2 ^ h * h) (rows es price h z j)).flatMap
      (Anchor.generate G es price)

/-- Maximize the realized potential drop, allowing the null move. -/
def run : Move.State V E :=
  choose (Move.energy es price) z
    ((offers G es price vs ts h z).map (Move.step G es price ts.toFinset k z))

theorem run_cases :
    run G es price vs ts k h z = z ∨
      ∃ u ∈ offers G es price vs ts h z,
        Move.step G es price ts.toFinset k z u = run G es price vs ts k h z := by
  unfold run
  exact (choose_spec _ _ _).1.imp_right List.mem_map.mp

theorem run_valid (hz : Move.valid G ts.toFinset k z) :
    Move.valid G ts.toFinset k (run G es price vs ts k h z) := by
  rcases run_cases G es price vs ts k h z with he | ⟨u, _, he⟩
  · rwa [he]
  · rw [← he]
    exact Move.step_valid _ _ _ _ _ _ _ hz

theorem run_nodup (hn : z.1.Nodup) : (run G es price vs ts k h z).1.Nodup := by
  rcases run_cases G es price vs ts k h z with he | ⟨u, _, he⟩
  · rwa [he]
  · rw [← he]
    exact Move.step_nodup _ _ _ _ _ _ _ hn

theorem run_le : Move.energy es price (run G es price vs ts k h z) ≤ Move.energy es price z :=
  (choose_spec _ _ _).2.1

theorem run_le_step {u : Move.State V E} (hu : u ∈ offers G es price vs ts h z) :
    Move.energy es price (run G es price vs ts k h z) ≤
      Move.energy es price (Move.step G es price ts.toFinset k z u) := by
  unfold run
  exact (choose_spec _ _ _).2.2 _ (List.mem_map_of_mem hu)

omit [DecidableEq V] in
private theorem tree_nonneg (hp : ∀ e, 0 ≤ price e) (t : BTree V)
    (hr : t.Routed (Normalize.Route G (fun e => (price e : ℝ)))) : 0 ≤ t.cost := by
  have edge {x y : V} {a : ℝ}
      (ha : Normalize.Route G (fun e => (price e : ℝ)) x y a) : 0 ≤ a := by
    obtain ⟨F, _, hcost⟩ := ha
    exact (Finset.sum_nonneg fun e _ => Rat.cast_nonneg.mpr (hp e)).trans hcost
  induction t with
  | tip => exact le_rfl
  | fork x l a r b ihl ihr =>
    obtain ⟨hl, ha, hrt, hb⟩ := hr
    exact add_nonneg (add_nonneg (add_nonneg (ihl hl) (edge ha)) (ihr hrt)) (edge hb)

/-- The threshold zero includes every retired edge, including those of
    zero price. The grid cardinality requirement therefore follows from
    the exact counts and the height bound. -/
theorem cuts_card (hp : ∀ e, 0 ≤ price e) (t : BTree V) (hh : t.height ≤ h)
    (D : Finset (V × V)) (hx : Cert.exactCuts ts.toFinset k z.1
      (Move.shares es price z) t.labels.toFinset D) : D.card ≤ 2 ^ h := by
  have he : Cert.heavy D (Move.shares es price z) 0 = D :=
    Finset.filter_eq_self.mpr fun j _ => Move.shares_nonneg es price z j hp
  rw [← he, hx 0]
  exact ((min_le_right _ _).trans (Nat.sub_le _ _)).trans
    (Finset.card_image_le.trans ((List.toFinset_card_le t.labels).trans
      (t.labels_len_le.trans (Nat.pow_le_pow_right (by decide) hh))))

private theorem cuts_mono {T K L : Finset V} {k : ℕ} {S : List (V × V)} {w : V × V → ℚ}
    {D D' : Finset (V × V)} (hd : Cert.exactCuts T k S w K D)
    (hd' : Cert.exactCuts T k S w L D') (q : ℚ)
    (hr : parts K (Cert.part S w q) ≤ parts L (Cert.part S w q)) :
    (D.filter (fun j => q ≤ w j)).card ≤ (D'.filter (fun j => q ≤ w j)).card := by
  change (Cert.heavy D w q).card ≤ (Cert.heavy D' w q).card
  rw [hd q, hd' q]
  exact min_le_min le_rfl (Nat.sub_le_sub_right hr 1)

/-- For every routed target and every exact retirement set, the same
    returned state realizes the rounded refund bound. Empty retirements
    are covered by the null move, even if the current witness list is empty. -/
theorem gain (hp : ∀ e, 0 ≤ price e) (he : ∀ e, e ∈ es) (hv : ∀ v, v ∈ vs)
    (hh : 0 < h) (hz : Move.valid G ts.toFinset k z)
    (t : BTree V) (hr : t.Routed (Normalize.Route G (fun e => (price e : ℝ))))
    (ht : t.height ≤ h) (hs : t.labels.toFinset ⊆ ts.toFinset)
    (D : Finset (V × V)) (hD : D ⊆ z.1.toFinset)
    (hx : Cert.exactCuts ts.toFinset k z.1 (Move.shares es price z) t.labels.toFinset D) :
    (1 - 1 / (h : ℝ)) * (∑ j ∈ D, (Move.shares es price z j : ℝ)) - Anchor.bound h * t.cost ≤
      (Move.energy es price z : ℝ) - (Move.energy es price (run G es price vs ts k h z) : ℝ) := by
  rcases Finset.eq_empty_or_nonempty D with rfl | hne
  · rw [Finset.sum_empty, mul_zero]
    exact (sub_nonpos.mpr (mul_nonneg (Anchor.bound_nonneg h) (tree_nonneg G price hp t hr))).trans
      (sub_nonneg.mpr (Rat.cast_le.mpr (run_le G es price vs ts k h z)))
  let _ : Fintype E := ⟨es.toFinset, fun e => List.mem_toFinset.mpr (he e)⟩
  let w := Move.shares es price z
  have hw (j : V × V) (_ : j ∈ z.1.toFinset) : 0 ≤ w j := Move.shares_nonneg es price z j hp
  obtain ⟨j, hj, hgrid⟩ := Grid.compare z.1.toFinset D w h hh hD hw
    (cuts_card es price ts k h z hp t ht D hx) (hne.mono hD)
  obtain ⟨a, ha, r, hq, hh', hrts, hprice, hrows⟩ :=
    Colors.complete G es price vs ts h (2 ^ h * h) (rows es price h z j) hp he hv t hr ht
      (fun x hx => List.mem_toFinset.mp (hs (List.mem_toFinset.mpr hx)))
  obtain ⟨u, hu, hi, hspan, hroute, hbudget⟩ := Anchor.generate_good hp hq hh'
  have ho : u ∈ offers G es price vs ts h z :=
    List.mem_flatMap.mpr ⟨j, List.mem_toFinset.mp hj, List.mem_flatMap.mpr ⟨a, ha, hu⟩⟩
  have hK : r.labels.toFinset ⊆ ts.toFinset :=
    fun x hx => List.mem_toFinset.mpr (hrts x (List.mem_toFinset.mp hx))
  have hKr : r.labels.toFinset.Nonempty := ⟨r.rep, List.mem_toFinset.mpr r.rep_mem⟩
  have hinside : inside u.1.toFinset ts.toFinset :=
    fun i h => ⟨hK (hi i h).1, hK (hi i h).2⟩
  let D' := Move.retired es price ts.toFinset k z u
  have hD' : D' ⊆ z.1.toFinset := Finset.sdiff_subset
  have hx' := Cert.exactCuts_of_real ts.toFinset k z.1 w r.labels.toFinset D' hD'
    (Move.retired_counts G es price ts.toFinset k z u r.labels.toFinset hz hK hKr hi hspan)
  have hrefund := hgrid D' hD' (fun i => cuts_mono hx hx'
    (Grid.point (w j) (2 ^ h * h) i) (hrows i))
  have hbudget' := hbudget.trans (mul_le_mul_of_nonneg_left hprice (Anchor.bound_nonneg h))
  have hstep := Move.step_drop G es price ts.toFinset k z u he hp hz hinside hroute
  exact (sub_le_sub hrefund hbudget').trans (hstep.trans
    (sub_le_sub_left (Rat.cast_le.mpr (run_le_step G es price vs ts k h z ho)) _))

theorem run_routes_nodup (hn : ∀ j, (z.2 j).Nodup) :
    ∀ j, ((run G es price vs ts k h z).2 j).Nodup := by
  rcases run_cases G es price vs ts k h z with he | ⟨u, _, he⟩
  · rwa [he]
  · rw [← he, Move.step]
    split
    · exact (Move.install_sizes _ _ _ _).2
    · exact hn

private theorem offer_height (j : V × V) {a : BTree.Shape V}
    (ha : a ∈ Colors.menu G es price vs ts h (2 ^ h * h) (rows es price h z j)) :
    a.height ≤ h := by
  obtain ⟨r, _, hs, hr, _⟩ := Colors.sound _ _ _ _ _ _ _ _ ha
  rw [← hs, BTree.shape_height]
  exact hr

/-- The offer list counts occurrences, including repeated guesses and ties. -/
theorem offers_length :
    let M := 2 ^ h * h
    let c := PerfectHash.colors (Colors.budget h M)
    let B := (vs.length + 2) ^ 2 * ((c ^ M + 1) ^ (2 ^ h) * max vs.length ts.length)
    (offers G es price vs ts h z).length ≤ z.1.length * (B * 2 ^ (2 ^ h - 1)) := by
  intro M c B
  rw [offers, List.length_flatMap]
  apply le_trans (List.sum_le_length_nsmul _ (B * 2 ^ (2 ^ h - 1)) ?_)
  · rw [List.length_map, smul_eq_mul]
  intro n hn
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hn
  rw [List.length_flatMap]
  apply le_trans (List.sum_le_length_nsmul _ (2 ^ (2 ^ h - 1)) ?_)
  · rw [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Colors.menu_length _ _ _ _ _ _ _ _)
  intro m hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  have ht := offer_height G es price vs ts h z j ha
  exact (Anchor.generate_length _ _ _ _).trans (Nat.pow_le_pow_right (by decide)
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) ht) 1))

theorem offers_size {u : Move.State V E} (hu : u ∈ offers G es price vs ts h z) :
    u.1.length + 1 ≤ 2 ^ h ∧ ∀ j, (u.2 j).length ≤ 2 * (h * es.length) := by
  obtain ⟨j, _, hm⟩ := List.mem_flatMap.mp hu
  obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hm
  have ht := offer_height G es price vs ts h z j ha
  obtain ⟨hl, hr⟩ := Anchor.generate_size hb
  exact ⟨hl.trans (Nat.pow_le_pow_right (by decide) ht), fun i =>
    (hr i).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht))⟩

end KSum.Best
