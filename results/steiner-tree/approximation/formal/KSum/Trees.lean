import KSum.Physical

namespace KSum

/-- Rooted binary tree. Only leaf labels are designated terminals. -/
inductive BTree (V : Type*) where
  | tip (terminal : V)
  | fork (site : V) (left : BTree V) (leftLength : ℝ)
      (right : BTree V) (rightLength : ℝ)

namespace BTree

variable {V : Type*}

def root : BTree V → V
  | .tip v => v
  | .fork v _ _ _ _ => v

def labels : BTree V → List V
  | .tip v => [v]
  | .fork _ l _ r _ => l.labels ++ r.labels

def height : BTree V → ℕ
  | .tip _ => 0
  | .fork _ l _ r _ => max l.height r.height + 1

noncomputable def cost : BTree V → ℝ
  | .tip _ => 0
  | .fork _ l a r b => l.cost + a + r.cost + b

def Nonneg : BTree V → Prop
  | .tip _ => True
  | .fork _ l a r b => l.Nonneg ∧ 0 ≤ a ∧ r.Nonneg ∧ 0 ≤ b

noncomputable def near : BTree V → ℝ
  | .tip _ => 0
  | .fork _ l a r b => min (a + l.near) (b + r.near)

noncomputable def far : BTree V → ℝ
  | .tip _ => 0
  | .fork _ l a r b => max (a + l.far) (b + r.far)

noncomputable def rep : BTree V → V
  | .tip v => v
  | .fork _ l a r b => if a + l.near ≤ b + r.near then l.rep else r.rep

noncomputable def nearMass : BTree V → ℝ
  | .tip _ => 0
  | .fork _ l a r b => l.nearMass + r.nearMass + min (a + l.near) (b + r.near)

theorem near_le_far (t : BTree V) : t.near ≤ t.far := by
  induction t with
  | tip => rfl
  | fork v l a r b hl _ =>
    exact (min_le_left _ _).trans ((add_le_add_right hl a).trans (le_max_left _ _))

theorem near_nonneg (t : BTree V) (hn : t.Nonneg) : 0 ≤ t.near := by
  induction t with
  | tip => exact le_rfl
  | fork v l a r b hl hr =>
    obtain ⟨hl', ha, hr', hb⟩ := hn
    exact le_min (add_nonneg ha (hl hl')) (add_nonneg hb (hr hr'))

theorem mass_add_far_le_cost (t : BTree V) : t.nearMass + t.far ≤ t.cost := by
  induction t with
  | tip => simp [nearMass, far, cost]
  | fork v l a r b hl hr =>
    have hmin :
        min (a + l.near) (b + r.near) ≤ min (a + l.far) (b + r.far) :=
      min_le_min (add_le_add_right (near_le_far l) a) (add_le_add_right (near_le_far r) b)
    change l.nearMass + r.nearMass + min (a + l.near) (b + r.near) +
      max (a + l.far) (b + r.far) ≤ _
    rw [cost]
    linarith [min_add_max (a + l.far) (b + r.far)]

theorem rep_mem (t : BTree V) : t.rep ∈ t.labels := by
  induction t with
  | tip => simp [rep, labels]
  | fork v l a r b hl hr =>
    simp only [rep, labels, List.mem_append]
    split
    · exact Or.inl hl
    · exact Or.inr hr

theorem labels_len_le (t : BTree V) : t.labels.length ≤ 2 ^ t.height := by
  induction t with
  | tip => simp [labels, height]
  | fork v l a r b hl hr =>
    have h1 : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have h2 : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    simp only [labels, List.length_append, height, pow_succ]
    omega

/-- Head of the current band and completed heads below it. d is the remaining
number of uncut levels below the current internal vertex. -/
noncomputable def bands (h : ℕ) : BTree V → ℕ → BTree V × List (BTree V)
  | .tip v, _ => (.tip v, [])
  | .fork v l a r b, 0 =>
    let L := bands h l (h - 1)
    let R := bands h r (h - 1)
    (.fork v (.tip l.rep) (a + l.near) (.tip r.rep) (b + r.near),
      L.1 :: (L.2 ++ (R.1 :: R.2)))
  | .fork v l a r b, d + 1 =>
    let L := bands h l d
    let R := bands h r d
    (.fork v L.1 a R.1 b, L.2 ++ R.2)

noncomputable def pieces (h : ℕ) (t : BTree V) (d : ℕ) : List (BTree V) :=
  (bands h t d).1 :: (bands h t d).2

noncomputable def extra (h : ℕ) : BTree V → ℕ → ℝ
  | .tip _, _ => 0
  | .fork _ l _ r _, 0 => extra h l (h - 1) + extra h r (h - 1) + l.near + r.near
  | .fork _ l _ r _, d + 1 => extra h l d + extra h r d

theorem pieces_cost (h : ℕ) (t : BTree V) (d : ℕ) :
    ((pieces h t d).map cost).sum = t.cost + extra h t d := by
  induction t generalizing d with
  | tip => simp [pieces, bands, cost, extra]
  | fork v l a r b hl hr =>
    cases d with
    | zero =>
      have hL := hl (h - 1)
      have hR := hr (h - 1)
      simp only [pieces, List.map_cons, List.sum_cons] at hL hR
      simp only [pieces, bands, List.map_cons, List.map_append, List.sum_cons,
        List.sum_append, cost, extra]
      linarith
    | succ d =>
      have hL := hl d
      have hR := hr d
      simp only [pieces, List.map_cons, List.sum_cons] at hL hR
      simp only [pieces, bands, List.map_cons, List.map_append, List.sum_cons,
        List.sum_append, cost, extra]
      linarith

theorem head_height (h : ℕ) (t : BTree V) (d : ℕ) :
    (bands h t d).1.height ≤ d + 1 := by
  induction t generalizing d with
  | tip => simp [bands, height]
  | fork v l a r b hl hr =>
    cases d with
    | zero => simp [bands, height]
    | succ d =>
      simp only [bands, height]
      exact Nat.add_le_add_right (max_le (hl d) (hr d)) 1

theorem pieces_height {h : ℕ} (t : BTree V) {d : ℕ} (hd : d < h) :
    ∀ q ∈ pieces h t d, q.height ≤ h := by
  induction t generalizing d with
  | tip =>
    intro q hq
    simp [pieces, bands] at hq
    subst q
    simp [height]
  | fork v l a r b hl hr =>
    intro q hq
    rcases List.mem_cons.mp hq with he | ht
    · subst q
      exact (head_height h _ _).trans hd
    · cases d with
      | zero =>
        simp only [bands, List.mem_cons, List.mem_append] at ht
        have hlt : h - 1 < h := by omega
        rcases ht with he | ht | he | ht
        · exact hl hlt q (List.mem_cons.mpr (Or.inl he))
        · exact hl hlt q (List.mem_cons.mpr (Or.inr ht))
        · exact hr hlt q (List.mem_cons.mpr (Or.inl he))
        · exact hr hlt q (List.mem_cons.mpr (Or.inr ht))
      | succ d =>
        simp only [bands, List.mem_append] at ht
        have hlt : d < h := by omega
        rcases ht with ht | ht
        · exact hl hlt q (List.mem_cons.mpr (Or.inr ht))
        · exact hr hlt q (List.mem_cons.mpr (Or.inr ht))

theorem extra_sum (t : BTree V) (q : ℕ) :
    ∑ d ∈ Finset.range (q + 1), extra (q + 1) t d = t.nearMass - t.near := by
  induction t with
  | tip => simp [extra, nearMass, near]
  | fork v l a r b hl hr =>
    rw [Finset.sum_range_succ']
    simp only [extra, Nat.add_sub_cancel, Finset.sum_add_distrib, nearMass, near]
    have hl' := Finset.sum_range_succ (extra (q + 1) l) q
    have hr' := Finset.sum_range_succ (extra (q + 1) r) q
    linarith

/-- The cost part of the restricted-component comparison for normalized binary trees. -/
theorem cheap_bounded_pieces (t : BTree V) (ht : t.Nonneg) (q : ℕ) :
    ∃ d < q + 1,
      (((pieces (q + 1) t d).map cost).sum ≤ (1 + 1 / ((q + 1 : ℕ) : ℝ)) * t.cost) ∧
      (∀ p ∈ pieces (q + 1) t d, p.labels.length ≤ 2 ^ (q + 1)) := by
  have hsum : ∑ d ∈ Finset.range (q + 1), extra (q + 1) t d ≤ t.cost := by
    rw [extra_sum]
    linarith [mass_add_far_le_cost t, near_nonneg t ht, (near_nonneg t ht).trans (near_le_far t)]
  have hex : ∃ d ∈ Finset.range (q + 1), extra (q + 1) t d ≤ t.cost / ((q + 1 : ℕ) : ℝ) := by
    by_contra! bad
    have htall := Finset.sum_lt_sum_of_nonempty
      (s := Finset.range (q + 1)) (f := fun _ => t.cost / ((q + 1 : ℕ) : ℝ))
      (g := extra (q + 1) t) (by simp) bad
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htall
    have hf : ((q + 1 : ℕ) : ℝ) * (t.cost / ((q + 1 : ℕ) : ℝ)) = t.cost := by
      field_simp
    linarith
  obtain ⟨d, hd, hcost⟩ := hex
  have hd' := Finset.mem_range.mp hd
  refine ⟨d, hd', ?_, fun p hp => (labels_len_le p).trans
    (Nat.pow_le_pow_right (by decide) (pieces_height t hd' p hp))⟩
  rw [pieces_cost]
  rwa [add_mul, one_mul, div_mul_eq_mul_div, one_mul, add_le_add_iff_left]

/-- Each child block embeds its label set in some final block. -/
theorem fork_embeds_children (h d : ℕ) (v : V) (l r : BTree V) (a b : ℝ) :
    let child := if d = 0 then h - 1 else d - 1
    let target := pieces h (.fork v l a r b) d
    (∀ p ∈ pieces h l child, ∃ q ∈ target, ∀ x ∈ p.labels, x ∈ q.labels) ∧
    (∀ p ∈ pieces h r child, ∃ q ∈ target, ∀ x ∈ p.labels, x ∈ q.labels) := by
  cases d with
  | zero =>
    simp only [ite_true]
    constructor
    · intro p hp
      refine ⟨p, ?_, fun _ hx => hx⟩
      simp only [pieces, bands, List.mem_cons, List.mem_append] at hp ⊢
      tauto
    · intro p hp
      refine ⟨p, ?_, fun _ hx => hx⟩
      simp only [pieces, bands, List.mem_cons, List.mem_append] at hp ⊢
      tauto
  | succ d =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    constructor
    · intro p hp
      rcases List.mem_cons.mp hp with he | hp
      · subst p
        exact ⟨(bands h (.fork v l a r b) (d + 1)).1, List.mem_cons_self, fun _ hx =>
          List.mem_append.mpr (Or.inl hx)⟩
      · refine ⟨p, ?_, fun _ hx => hx⟩
        exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl hp)))
    · intro p hp
      rcases List.mem_cons.mp hp with he | hp
      · subst p
        exact ⟨(bands h (.fork v l a r b) (d + 1)).1, List.mem_cons_self, fun _ hx =>
          List.mem_append.mpr (Or.inr hx)⟩
      · refine ⟨p, ?_, fun _ hx => hx⟩
        exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr hp)))

theorem rep_in_head (h : ℕ) (t : BTree V) (d : ℕ) :
    t.rep ∈ (bands h t d).1.labels := by
  induction t generalizing d with
  | tip => simp [rep, bands, labels]
  | fork v l a r b hl hr =>
    cases d with
    | zero =>
      simp only [rep, bands, labels, List.mem_cons, List.mem_append]
      split <;> simp
    | succ d =>
      simp only [rep, bands, labels, List.mem_append]
      split
      · exact Or.inl (hl d)
      · exact Or.inr (hr d)

theorem child_reps_in_head (h d : ℕ) (v : V) (l r : BTree V) (a b : ℝ) :
    l.rep ∈ (bands h (.fork v l a r b) d).1.labels ∧
    r.rep ∈ (bands h (.fork v l a r b) d).1.labels := by
  cases d with
  | zero => simp [bands, labels]
  | succ d =>
    simp only [bands, labels, List.mem_append]
    exact ⟨Or.inl (rep_in_head h l d), Or.inr (rep_in_head h r d)⟩

def Meets (ps : List (BTree V)) (x y : V) : Prop :=
  ∃ p ∈ ps, x ∈ p.labels ∧ y ∈ p.labels

abbrev Linked (ps : List (BTree V)) := Relation.ReflTransGen (Meets ps)

theorem linked_of_embed {P Q : List (BTree V)}
    (emb : ∀ p ∈ P, ∃ q ∈ Q, ∀ z ∈ p.labels, z ∈ q.labels)
    {x y : V} (h : Linked P x y) : Linked Q x y := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨p, hp, hx, hy⟩ := hstep
    obtain ⟨q, hq, hsub⟩ := emb p hp
    exact ih.tail ⟨q, hq, hsub _ hx, hsub _ hy⟩

/-- Every leaf is connected to the representative through shared piece labels. -/
theorem linked_rep (h : ℕ) (t : BTree V) (d : ℕ) {x : V} (hx : x ∈ t.labels) :
    Linked (pieces h t d) x t.rep := by
  induction t generalizing d with
  | tip v =>
    have he : x = v := by simpa [labels] using hx
    subst x
    exact .refl
  | fork v l a r b hl hr =>
    have hs := child_reps_in_head h d v l r a b
    have hrep := rep_in_head h (.fork v l a r b) d
    obtain ⟨hlift, hright⟩ := fork_embeds_children h d v l r a b
    rw [labels, List.mem_append] at hx
    rcases hx with hlx | hrx
    · have hx' := linked_of_embed hlift (hl (if d = 0 then h - 1 else d - 1) hlx)
      exact hx'.tail ⟨_, List.mem_cons_self, hs.1, hrep⟩
    · have hx' := linked_of_embed hright (hr (if d = 0 then h - 1 else d - 1) hrx)
      exact hx'.tail ⟨_, List.mem_cons_self, hs.2, hrep⟩

/-- All input terminal labels occur. No other terminal label is introduced. -/
theorem labels_pieces_iff (h : ℕ) (t : BTree V) (d : ℕ) (x : V) :
    x ∈ (pieces h t d).flatMap labels ↔ x ∈ t.labels := by
  induction t generalizing d with
  | tip v => simp [pieces, bands]
  | fork v l a r b hl hr =>
    cases d with
    | zero =>
      have hL := hl (h - 1)
      have hR := hr (h - 1)
      have h₁ : x = l.rep → x ∈ l.labels := fun he => he.symm ▸ rep_mem l
      have h₂ : x = r.rep → x ∈ r.labels := fun he => he.symm ▸ rep_mem r
      simp only [pieces, bands, labels, List.flatMap_cons, List.flatMap_append,
        List.mem_append, List.mem_singleton] at hL hR ⊢
      tauto
    | succ d =>
      have hL := hl d
      have hR := hr d
      simp only [pieces, bands, labels, List.flatMap_cons, List.flatMap_append,
        List.mem_append] at hL hR ⊢
      tauto

theorem piece_labels_subset (h : ℕ) (t : BTree V) (d : ℕ) {p : BTree V}
    (hp : p ∈ pieces h t d) : ∀ x ∈ p.labels, x ∈ t.labels :=
  fun x hx => (labels_pieces_iff h t d x).mp (List.mem_flatMap.mpr ⟨p, hp, hx⟩)

/-- Each quote is implemented by a route between the indicated sites. -/
def Routed (Link : V → V → ℝ → Prop) : BTree V → Prop
  | .tip _ => True
  | .fork v l a r b => l.Routed Link ∧ Link v l.root a ∧ r.Routed Link ∧ Link v r.root b

theorem near_routed (Link : V → V → ℝ → Prop)
    (start : ∀ v, Link v v 0)
    (glue : ∀ {u v w a b}, Link u v a → Link v w b → Link u w (a + b))
    (t : BTree V) (good : t.Routed Link) :
    Link t.root t.rep t.near := by
  induction t with
  | tip v => exact start v
  | fork v l a r b ihL ihR =>
    obtain ⟨gl, pl, gr, pr⟩ := good
    by_cases hc : a + l.near ≤ b + r.near
    · simpa only [root, rep, hc, ite_true, near, min_eq_left hc] using glue pl (ihL gl)
    · have hc' : b + r.near ≤ a + l.near := le_of_lt (lt_of_not_ge hc)
      simpa only [root, rep, hc, ite_false, near, min_eq_right hc'] using glue pr (ihR gr)

theorem band_root (h : ℕ) (t : BTree V) (d : ℕ) : (bands h t d).1.root = t.root := by
  cases t <;> cases d <;> rfl

theorem pieces_routed (Link : V → V → ℝ → Prop)
    (start : ∀ v, Link v v 0)
    (glue : ∀ {u v w a b}, Link u v a → Link v w b → Link u w (a + b))
    (h : ℕ) (t : BTree V) (d : ℕ) (good : t.Routed Link) :
    ∀ p ∈ pieces h t d, p.Routed Link := by
  induction t generalizing d with
  | tip v =>
    intro p hp
    simp [pieces, bands] at hp
    subst p
    trivial
  | fork v l a r b ihL ihR =>
    obtain ⟨gl, pl, gr, pr⟩ := good
    intro p hp
    cases d with
    | zero =>
      simp only [pieces, bands, List.mem_cons, List.mem_append] at hp
      rcases hp with he | he | hl | he | hr
      · subst p
        exact ⟨trivial, glue pl (near_routed Link start glue l gl),
          trivial, glue pr (near_routed Link start glue r gr)⟩
      · subst p
        exact ihL _ gl _ List.mem_cons_self
      · exact ihL _ gl p (List.mem_cons.mpr (Or.inr hl))
      · subst p
        exact ihR _ gr _ List.mem_cons_self
      · exact ihR _ gr p (List.mem_cons.mpr (Or.inr hr))
    | succ d =>
      simp only [pieces, bands, List.mem_cons, List.mem_append] at hp
      rcases hp with he | hl | hr
      · subst p
        exact ⟨ihL d gl _ List.mem_cons_self, by simpa only [band_root] using pl,
          ihR d gr _ List.mem_cons_self, by simpa only [band_root] using pr⟩
      · exact ihL d gl p (List.mem_cons.mpr (Or.inr hl))
      · exact ihR d gr p (List.mem_cons.mpr (Or.inr hr))

end BTree
end KSum

namespace KSum
namespace Normalize

open Physical

variable {V E : Type*} [DecidableEq E]
variable (G : Network V E) (price : E → ℝ)

def Route (x y : V) (value : ℝ) : Prop :=
  ∃ edges : Finset E, Reach G edges x y ∧ bill price edges ≤ value

private theorem rev {A : Finset E} {x y : V} (h : Reach G A x y) : Reach G A y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact Network.compose G (.tail .refl (G.adj_symm hstep)) ih

theorem route_zero (x : V) : Route G price x x 0 :=
  ⟨∅, .refl, by simp [bill]⟩

theorem route_add (hp : ∀ e, 0 ≤ price e) {x y z : V} {a b : ℝ}
    (first : Route G price x y a) (second : Route G price y z b) :
    Route G price x z (a + b) := by
  obtain ⟨A, ha, hca⟩ := first
  obtain ⟨B, hb, hcb⟩ := second
  exact ⟨A ∪ B,
    Network.compose G (reach_mono G Finset.subset_union_left ha)
      (reach_mono G Finset.subset_union_right hb),
    (bill_union_le price A B hp).trans (add_le_add hca hcb)⟩

private theorem reach_edge {A : Finset E} {e : E} {x y : V}
    (he : e ∈ A) (ends : G.ends e = (x, y) ∨ G.ends e = (y, x)) :
    Reach G A x y :=
  .tail .refl ⟨e, by simp [active, he], ends⟩

private theorem route_edge (e : E) {x y : V}
    (ends : G.ends e = (x, y) ∨ G.ends e = (y, x)) :
    Route G price x y (price e) :=
  ⟨{e}, reach_edge G (Finset.mem_singleton_self _) ends, by simp [bill]⟩

noncomputable def side (A : Finset E) (x : V) : Finset E := by
  classical
  exact A.filter (fun e => Reach G A x (G.ends e).1)

theorem side_subset (A : Finset E) (x : V) : side G A x ⊆ A := by
  classical
  unfold side
  exact Finset.filter_subset _ _

private theorem path_fst {A : Finset E} {x u v : V} {e : E}
    (h : Reach G A x u) (he : e ∈ A)
    (ends : G.ends e = (u, v) ∨ G.ends e = (v, u)) :
    Reach G A x (G.ends e).1 := by
  rcases ends with heq | heq
  · simpa [heq] using h
  · rw [heq]
    exact Network.compose G h (reach_edge G he (Or.inr heq))

theorem reach_side_iff {A : Finset E} {x u : V} :
    Reach G (side G A x) x u ↔ Reach G A x u := by
  classical
  refine ⟨reach_mono G (side_subset G A x), fun h => ?_⟩
  induction h with
  | refl => exact .refl
  | tail path step ih =>
    obtain ⟨e, he, hend⟩ := step
    have heA : e ∈ A := by simpa [active] using he
    have hp := path_fst G path heA hend
    exact .tail ih ⟨e, by simp [active, side, heA, hp], hend⟩

theorem reach_other_side_iff {A : Finset E} {x y u : V} (sep : ¬ Reach G A x y) :
    Reach G (A \ side G A x) y u ↔ Reach G A y u := by
  classical
  refine ⟨reach_mono G Finset.sdiff_subset, fun h => ?_⟩
  induction h with
  | refl => exact .refl
  | tail path step ih =>
    obtain ⟨e, he, hend⟩ := step
    have heA : e ∈ A := by simpa [active] using he
    have hp := path_fst G path heA hend
    have hnot : ¬ Reach G A x (G.ends e).1 :=
      fun h => sep (Network.compose G h (rev G hp))
    exact .tail ih ⟨e, by simp [active, side, heA, hnot], hend⟩

theorem reach_split {F : Finset E} {e : E} {x y u : V}
    (he : e ∈ F) (ends : G.ends e = (x, y) ∨ G.ends e = (y, x))
    (sep : ¬ Reach G (F.erase e) x y) :
    Reach G F x u ↔
      Reach G (side G (F.erase e) x) x u ∨
      Reach G (F.erase e \ side G (F.erase e) x) y u := by
  rw [reach_side_iff, reach_other_side_iff G sep]
  have heq : insert e (F.erase e) = F := Finset.insert_erase he
  constructor
  · intro h
    rw [← heq] at h
    have hs := reach_insert_cases G h
    rcases ends with end₀ | end₁
    · simp only [end₀] at hs
      rcases hs with hl | ⟨_, hr⟩ | ⟨hx, _⟩
      · exact Or.inl hl
      · exact Or.inr hr
      · exact (sep hx).elim
    · simp only [end₁] at hs
      rcases hs with hl | ⟨hx, _⟩ | ⟨_, hr⟩
      · exact Or.inl hl
      · exact (sep hx).elim
      · exact Or.inr hr
  · rintro (h | h)
    · exact reach_mono G (Finset.erase_subset ..) h
    · exact Network.compose G (reach_edge G he ends)
        (reach_mono G (Finset.erase_subset ..) h)

theorem separated_sides {A : Finset E} {x y u : V} (sep : ¬ Reach G A x y)
    (hx : Reach G (side G A x) x u) (hy : Reach G (A \ side G A x) y u) : False := by
  exact sep (Network.compose G
    ((reach_side_iff G).mp hx) (rev G ((reach_other_side_iff G sep).mp hy)))

private theorem bill_split {F : Finset E} {e : E} (x : V) (he : e ∈ F) :
    bill price (side G (F.erase e) x) + bill price (F.erase e \ side G (F.erase e) x) +
      price e = bill price F := by
  classical
  let L := side G (F.erase e) x
  let B := F.erase e
  have hsub : L ⊆ B := side_subset G B x
  have hd : Disjoint L (B \ L) :=
    Finset.disjoint_left.mpr (fun _ h h' => (Finset.mem_sdiff.mp h').2 h)
  change bill price L + bill price (B \ L) + price e = bill price F
  unfold bill
  rw [← Finset.sum_union hd, Finset.union_sdiff_of_subset hsub]
  exact Finset.sum_erase_add _ _ he

omit [DecidableEq E] in
private theorem bill_nonneg (A : Finset E) (hp : ∀ e, 0 ≤ price e) : 0 ≤ bill price A :=
  Finset.sum_nonneg fun e _ => hp e

/-- Normalize one original component into a routed binary tree and a stem.
Unary chains are absorbed into the stem, and branching at a marked vertex
may use a zero-length edge to its leaf copy. -/
theorem rooted_normalization (hp : ∀ e, 0 ≤ price e) (T : Finset V)
    (F : Finset E) (x : V) (hf : Forest G F)
    (someTerminal : ∃ u ∈ T, Reach G F x u) :
    ∃ t : BTree V, ∃ stem : ℝ, t.Nonneg ∧ 0 ≤ stem ∧
      Route G price x t.root stem ∧ t.Routed (Route G price) ∧
      stem + t.cost ≤ bill price F ∧ t.labels.Nodup ∧
      ∀ v, v ∈ t.labels ↔ v ∈ T ∧ Reach G F x v := by
  classical
  induction F using Finset.strongInductionOn generalizing x with
  | _ F ih =>
    by_cases more : ∃ u ∈ T, u ≠ x ∧ Reach G F x u
    · obtain ⟨v, _, hv, path⟩ := more
      have ht : G.incidentAt (active F) x :=
        ((Network.incident G path).resolve_left hv.symm).1
      obtain ⟨y, e, he', hend⟩ := ht
      have he : e ∈ F := by simpa [active] using he'
      let B := F.erase e
      let L := side G B x
      let R := B \ L
      have hsep : ¬ Reach G B x y := by
        intro h
        apply hf e he
        rcases hend with end₀ | end₁
        · simpa [end₀] using h
        · simpa [end₁] using rev G h
      have hls : L ⊆ B := side_subset G B x
      have hrs : R ⊆ B := Finset.sdiff_subset
      have hsL : L ⊂ F := lt_of_le_of_lt hls (Finset.erase_ssubset he)
      have hsR : R ⊂ F := lt_of_le_of_lt hrs (Finset.erase_ssubset he)
      have split (u : V) : Reach G F x u ↔ Reach G L x u ∨ Reach G R y u :=
        reach_split G he hend hsep
      have billEq : bill price L + bill price R + price e = bill price F :=
        bill_split G price x he
      by_cases hl : ∃ u ∈ T, Reach G L x u
      · obtain ⟨l, a, hnL, ha, pathL, routedL, costL, nodupL, labelsL⟩ :=
          ih L hsL x (hf.mono G hsL.subset) hl
        by_cases hr : ∃ u ∈ T, Reach G R y u
        · obtain ⟨r, b, hnR, hb, pathR, routedR, costR, nodupR, labelsR⟩ :=
            ih R hsR y (hf.mono G hsR.subset) hr
          refine ⟨.fork x l a r (price e + b), 0, ⟨hnL, ha, hnR, add_nonneg (hp e) hb⟩,
            le_rfl, route_zero G price x, ⟨routedL, pathL, routedR,
            route_add G price hp (route_edge G price e hend) pathR⟩, ?_, ?_, ?_⟩
          · simp only [BTree.cost]
            linarith
          · rw [BTree.labels, List.nodup_append]
            exact ⟨nodupL, nodupR, fun u hu v hv huv => separated_sides G hsep
              ((labelsL u).mp hu).2 ((labelsR u).mp (huv ▸ hv)).2⟩
          · intro u
            simp only [BTree.labels, List.mem_append, labelsL, labelsR, split]
            tauto
        · refine ⟨l, a, hnL, ha, pathL, routedL, ?_, nodupL, fun u => ?_⟩
          · linarith [bill_nonneg price R hp, hp e]
          · rw [labelsL, split]
            exact ⟨fun ⟨hu, hp'⟩ => ⟨hu, Or.inl hp'⟩,
              fun ⟨hu, hp'⟩ => ⟨hu, hp'.resolve_right (fun h => hr ⟨u, hu, h⟩)⟩⟩
      · have hr : ∃ u ∈ T, Reach G R y u := by
          obtain ⟨u, hu, huF⟩ := someTerminal
          exact ⟨u, hu, ((split u).mp huF).resolve_left (fun h => hl ⟨u, hu, h⟩)⟩
        obtain ⟨r, b, hnR, hb, pathR, routedR, costR, nodupR, labelsR⟩ :=
          ih R hsR y (hf.mono G hsR.subset) hr
        refine ⟨r, price e + b, hnR, add_nonneg (hp e) hb, route_add G price hp
          (route_edge G price e hend) pathR, routedR, ?_, nodupR, fun u => ?_⟩
        · linarith [bill_nonneg price L hp]
        · rw [labelsR, split]
          exact ⟨fun ⟨hu, hp'⟩ => ⟨hu, Or.inr hp'⟩,
            fun ⟨hu, hp'⟩ => ⟨hu, hp'.resolve_left (fun h => hl ⟨u, hu, h⟩)⟩⟩
    · obtain ⟨u, hu, hux⟩ := someTerminal
      have hx : x ∈ T := by
        by_contra h
        exact more ⟨u, hu, fun eq => h (eq ▸ hu), hux⟩
      refine ⟨.tip x, 0, trivial, le_rfl, route_zero G price x, trivial, ?_, by simp [BTree.labels], ?_⟩
      · simpa [BTree.cost] using bill_nonneg price F hp
      · intro v
        simp only [BTree.labels, List.mem_singleton]
        exact ⟨fun he => he.symm ▸ ⟨hx, .refl⟩,
          fun ⟨hv, hr⟩ => by by_contra he; exact more ⟨v, hv, he, hr⟩⟩

private theorem pieces_link {t : BTree V} (h d : ℕ) {x y : V}
    (hx : x ∈ t.labels) (hy : y ∈ t.labels) :
    BTree.Linked (t.pieces h d) x y := by
  have reverse {a b : V} (hr : BTree.Linked (t.pieces h d) a b) :
      BTree.Linked (t.pieces h d) b a := by
    induction hr with
    | refl => exact .refl
    | tail _ hstep ih =>
      obtain ⟨p, hp, ha, hb⟩ := hstep
      exact (Relation.ReflTransGen.single ⟨p, hp, hb, ha⟩).trans ih
  exact (t.linked_rep h d hx).trans (reverse (t.linked_rep h d hy))

private theorem side_disjoint (F : Finset E) (R : Finset V) {T : Finset V}
    (hR : Representatives G F T R) :
    (R : Set V).PairwiseDisjoint (side G F) := by
  classical
  intro r hr s hs hrs
  apply Finset.disjoint_left.mpr
  intro e h₁ h₂
  have h₁' : Reach G F r (G.ends e).1 := (Finset.mem_filter.mp h₁).2
  have h₂' : Reach G F s (G.ends e).1 := (Finset.mem_filter.mp h₂).2
  exact hrs (hR.separate r hr s hs (Network.compose G h₁' (rev G h₂')))

/-- Comparison library directly from any original-graph forest of the stated quota.
The lists keep repeated pieces as separate occurrences and charge their quotes. -/
theorem bounded_comparison_from_graph (hp : ∀ e, 0 ≤ price e) (T : Finset V)
    (F : Finset E) (hf : Forest G F) (R : Finset V)
    (hR : Representatives G F T R) (q : ℕ) :
    ∃ family : V → List (BTree V),
      (∀ r ∈ R, ∀ p ∈ family r, p.Routed (Route G price) ∧
        p.height ≤ q + 1 ∧ p.labels.length ≤ 2 ^ (q + 1) ∧
        ∀ v ∈ p.labels, v ∈ T ∧ Reach G F r v) ∧
      (∀ r ∈ R, ∀ u ∈ T, Reach G F r u → u ∈ (family r).flatMap BTree.labels) ∧
      (∀ r ∈ R, ∀ u ∈ T, ∀ v ∈ T, Reach G F r u → Reach G F r v →
        BTree.Linked (family r) u v) ∧
      (∑ r ∈ R, ((family r).map BTree.cost).sum) ≤
        (1 + 1 / ((q + 1 : ℕ) : ℝ)) * bill price F := by
  classical
  let α : ℝ := 1 + 1 / ((q + 1 : ℕ) : ℝ)
  have ha : 0 ≤ α := by dsimp [α]; positivity
  have one (r : V) (hr : r ∈ R) :
      ∃ ps : List (BTree V),
        (∀ p ∈ ps, p.Routed (Route G price) ∧
          p.height ≤ q + 1 ∧ p.labels.length ≤ 2 ^ (q + 1) ∧
          ∀ v ∈ p.labels, v ∈ T ∧ Reach G F r v) ∧
        (∀ u ∈ T, Reach G F r u → u ∈ ps.flatMap BTree.labels) ∧
        (∀ u ∈ T, ∀ v ∈ T, Reach G F r u → Reach G F r v → BTree.Linked ps u v) ∧
        (ps.map BTree.cost).sum ≤ α * bill price (side G F r) := by
    obtain ⟨t, a, hn, hstem, _, hroute, hcost, _, hl⟩ :=
      rooted_normalization G price hp T (side G F r) r (hf.mono G (side_subset G F r))
        ⟨r, hR.subset hr, .refl⟩
    have hlabels (u : V) : u ∈ t.labels ↔ u ∈ T ∧ Reach G F r u := by
      rw [hl, reach_side_iff]
    obtain ⟨d, hd, hbudget, hsize⟩ := t.cheap_bounded_pieces hn q
    refine ⟨t.pieces (q + 1) d, ?_, ?_, ?_, hbudget.trans ?_⟩
    · intro p h
      exact ⟨t.pieces_routed (Route G price) (route_zero G price) (route_add G price hp)
        (q + 1) d hroute p h, t.pieces_height hd p h, hsize p h, fun u hu =>
        (hlabels u).mp (t.piece_labels_subset (q + 1) d h u hu)⟩
    · intro u hu hru
      exact (t.labels_pieces_iff (q + 1) d u).mpr ((hlabels u).mpr ⟨hu, hru⟩)
    · intro u hu v hv hru hrv
      exact pieces_link (q + 1) d ((hlabels u).mpr ⟨hu, hru⟩) ((hlabels v).mpr ⟨hv, hrv⟩)
    · exact mul_le_mul_of_nonneg_left (by linarith) ha
  let family (r : V) := if h : r ∈ R then Classical.choose (one r h) else []
  have spec (r : V) (hr : r ∈ R) := Classical.choose_spec (one r hr)
  refine ⟨family, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simpa [family, hr] using (spec r hr).1
  · intro r hr
    simpa [family, hr] using (spec r hr).2.1
  · intro r hr
    simpa [family, hr] using (spec r hr).2.2.1
  · have hsub : R.biUnion (side G F) ⊆ F := by
      intro e he
      obtain ⟨r, _, hf'⟩ := Finset.mem_biUnion.mp he
      exact side_subset G F r hf'
    have hcost : bill price (R.biUnion (side G F)) ≤ bill price F := by
      unfold bill
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hp e)
    calc
      _ ≤ ∑ r ∈ R, α * bill price (side G F r) :=
        Finset.sum_le_sum fun r hr => by simpa [family, hr] using (spec r hr).2.2.2
      _ = α * bill price (R.biUnion (side G F)) := by
        rw [← Finset.mul_sum]
        congr 1
        exact (Finset.sum_biUnion (side_disjoint G F R hR)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hcost ha

end Normalize
end KSum

namespace KSum

/-- A menu realizing each same-piece terminal connection contains a forest of
the requested hard rank. The realization can have overlaps and repeated identities. -/
theorem comparison_rank_from_pieces
    {V E W : Type*} [DecidableEq E] [DecidableEq W]
    (G : Network V E) (wG : Network V W)
    (T : Finset V) (k : ℕ) (hk : k ≤ T.card) (F : Finset E) (R : Finset V)
    (hR : Physical.Representatives G F T R) (hRc : R.card = k)
    (family : V → List (BTree V))
    (linked : ∀ r ∈ R, ∀ u ∈ T, Physical.Reach G F r u → BTree.Linked (family r) u r)
    (U : Finset W) (ends : ∀ e ∈ U, (wG.ends e).1 ∈ T ∧ (wG.ends e).2 ∈ T)
    (lift : ∀ r ∈ R, ∀ p ∈ family r, ∀ x ∈ p.labels, ∀ y ∈ p.labels,
      Physical.Reach wG U x y) :
    ∃ C ⊆ U, Physical.Forest wG C ∧ C.card = T.card - k := by
  classical
  obtain ⟨P, hP⟩ := Physical.representatives_exist wG U T
  have revF {x y : V} (h : Physical.Reach G F x y) : Physical.Reach G F y x := by
    induction h with
    | refl => exact .refl
    | tail _ hstep ih =>
      exact Network.compose G (.tail .refl (G.adj_symm hstep)) ih
  have revU {x y : V} (h : Physical.Reach wG U x y) : Physical.Reach wG U y x := by
    induction h with
    | refl => exact .refl
    | tail _ hstep ih =>
      exact Network.compose wG (.tail .refl (wG.adj_symm hstep)) ih
  have hwalk (r : V) (hr : r ∈ R) {u v : V} (h : BTree.Linked (family r) u v) :
      Physical.Reach wG U u v := by
    induction h with
    | refl => exact .refl
    | tail _ hs ih =>
      obtain ⟨p, hp, hx, hy⟩ := hs
      exact Network.compose wG ih (lift r hr p hp _ hx _ hy)
  have reaches (u : V) (hu : u ∈ P) : ∃ r ∈ R, Physical.Reach wG U u r := by
    obtain ⟨r, hr, hu'⟩ := hR.covers u (hP.subset hu)
    exact ⟨r, hr, hwalk r hr (linked r hr u (hP.subset hu) (revF hu'))⟩
  let select (u : V) := if hu : u ∈ P then Classical.choose (reaches u hu) else u
  have hselect (u : V) (hu : u ∈ P) : select u ∈ R ∧ Physical.Reach wG U u (select u) := by
    simpa [select, hu] using Classical.choose_spec (reaches u hu)
  have hc : P.card ≤ R.card := by
    apply Finset.card_le_card_of_injOn select
    · exact fun u hu => (hselect u hu).1
    · intro u hu v hv huv
      apply hP.separate u hu v hv
      have p := (hselect u hu).2
      have q := (hselect v hv).2
      rw [huv] at p
      exact Network.compose wG p (revU q)
  exact Physical.forest_trim_rank wG ends (hc.trans hRc.le) hk ⟨P, hP, rfl⟩

end KSum

namespace KSum.BTree

variable {V Q : Type*}

/-- The unweighted topology with a site at every position. -/
inductive Shape (V : Type*)
  | leaf (terminal : V)
  | join (site : V) (left right : Shape V)
  deriving DecidableEq

def Shape.root : Shape V → V
  | .leaf v => v
  | .join v _ _ => v

def Shape.height : Shape V → ℕ
  | .leaf _ => 0
  | .join _ l r => 1 + max l.height r.height

def shape : BTree V → Shape V
  | .tip v => .leaf v
  | .fork v l _ r _ => .join v l.shape r.shape

theorem shape_height (t : BTree V) : t.shape.height = t.height := by
  induction t with
  | tip => rfl
  | fork _ _ _ _ _ hl hr => simp [shape, Shape.height, height, hl, hr, Nat.add_comm]

theorem shape_root (t : BTree V) : t.shape.root = t.root := by cases t <;> rfl

/-- Unknown distances are represented by none. The program requires
only the distance lookup and the node labels to recover every edge quote. -/
def quoteShape (distance : V → V → Option Q) (asReal : Q → ℝ) : Shape V → Option (BTree V)
  | .leaf v => some (.tip v)
  | .join v L R =>
    match quoteShape distance asReal L, quoteShape distance asReal R,
        distance v L.root, distance v R.root with
    | some l, some r, some a, some b => some (.fork v l (asReal a) r (asReal b))
    | _, _, _, _ => none

end KSum.BTree
