import KSum.Network

namespace KSum

noncomputable def H : ℕ → ℝ
  | 0 => 0
  | n + 1 => H n + 1 / ((n + 1 : ℕ) : ℝ)

@[simp] theorem H_zero : H 0 = 0 := rfl

@[simp] theorem H_succ (n : ℕ) : H (n + 1) = H n + 1 / ((n + 1 : ℕ) : ℝ) := rfl

/-- Removing n-m out of n witnesses saves at least their old, uniform shares. -/
theorem harmonic_drop {m n : ℕ} (hmn : m ≤ n) :
    ((n - m : ℕ) : ℝ) / (n : ℝ) ≤ H n - H m := by
  induction n with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst m
    simp
  | succ n ih =>
    by_cases he : m = n + 1
    · subst m
      simp
    · have hm : m ≤ n := by omega
      have hs : n + 1 - m = (n - m) + 1 := by omega
      have hs' : (((n + 1 - m : ℕ) : ℝ)) = ((n - m : ℕ) : ℝ) + 1 := by
        rw [hs, Nat.cast_add, Nat.cast_one]
      have hle : ((n - m : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
          ((n - m : ℕ) : ℝ) / (n : ℝ) := by
        by_cases hn : n = 0
        · subst n
          simp
        · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by exact_mod_cast Nat.le_succ n)
      rw [H_succ, hs', add_div]
      linarith [hle.trans (ih hm)]

theorem H_mono : Monotone H := by
  intro m n h
  have hn : 0 ≤ ((n - m : ℕ) : ℝ) / (n : ℝ) := by positivity
  linarith [harmonic_drop h, hn]

theorem H_nonneg (n : ℕ) : 0 ≤ H n := by
  simpa using H_mono (Nat.zero_le n)

theorem one_le_H {n : ℕ} (hn : 0 < n) : 1 ≤ H n := by
  have hh : H 1 ≤ H n := H_mono hn
  norm_num [H] at hh
  exact hh

theorem geometric_harmonic_bound (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) ≤ Real.log 4 := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := (1 / 2 : ℝ)) (by norm_num)
  have hf := Summable.sum_le_tsum (Finset.range n) (fun i _ => by positivity) hs.summable
  rw [hs.tsum_eq] at hf
  have he : Real.log (4 : ℝ) = 2 * (-Real.log (1 - 1 / 2 : ℝ)) := by
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul h2 h2,
      show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  rw [he]
  calc
    _ = 2 * (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) / (↑i + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hf (by norm_num)

section Ledger

variable {E W : Type*} [DecidableEq W]

noncomputable def billed (f : Finset E) (price : E → ℝ) (witness : E → Finset W) : ℝ :=
  ∑ e ∈ f, if (witness e).Nonempty then price e else 0

noncomputable def potential (f : Finset E) (price : E → ℝ) (witness : E → Finset W) : ℝ :=
  ∑ e ∈ f, price e * H (witness e).card

noncomputable def share (f : Finset E) (price : E → ℝ) (witness : E → Finset W) (w : W) : ℝ :=
  ∑ e ∈ f, if w ∈ witness e then price e / ((witness e).card : ℝ) else 0

theorem sum_mask (s t : Finset W) (a : ℝ) :
    (∑ w ∈ s, if w ∈ t then a else 0) = ((s ∩ t).card : ℝ) * a := by
  have he : s.filter (· ∈ t) = s ∩ t := by ext w; simp
  rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul]

theorem sum_share (f : Finset E) (price : E → ℝ) (witness : E → Finset W) (s : Finset W)
    (hs : ∀ e ∈ f, witness e ⊆ s) :
    ∑ w ∈ s, share f price witness w = billed f price witness := by
  unfold share billed
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [sum_mask, Finset.inter_eq_right.mpr (hs e he)]
  by_cases hw : (witness e).Nonempty
  · have hd : ((witness e).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr hw).ne'
    simp only [hw, ite_true]
    field_simp
  · have hz : witness e = ∅ := Finset.not_nonempty_iff_eq_empty.mp hw
    simp [hz]

omit [DecidableEq W] in
theorem billed_le_potential (f : Finset E) (price : E → ℝ) (witness : E → Finset W)
    (hp : ∀ e ∈ f, 0 ≤ price e) :
    billed f price witness ≤ potential f price witness := by
  unfold billed potential
  apply Finset.sum_le_sum
  intro e he
  by_cases hw : (witness e).Nonempty
  · simp only [hw, ite_true]
    have hh := mul_le_mul_of_nonneg_left (one_le_H (Finset.card_pos.mpr hw)) (hp e he)
    simpa using hh
  · simp [Finset.not_nonempty_iff_eq_empty.mp hw]

theorem refund_le_potential_drop (f : Finset E) (price : E → ℝ) (witness : E → Finset W)
    (drop : Finset W) (hp : ∀ e ∈ f, 0 ≤ price e) :
    (∑ w ∈ drop, share f price witness w) ≤
      potential f price witness - potential f price (fun e => witness e \ drop) := by
  unfold share potential
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro e he
  rw [sum_mask]
  have hc := Finset.card_sdiff_add_card_inter (witness e) drop
  have hs : (drop ∩ witness e).card = (witness e).card - (witness e \ drop).card := by
    rw [Finset.inter_comm]
    omega
  rw [hs]
  have hb := harmonic_drop (Finset.card_le_card (Finset.sdiff_subset : witness e \ drop ⊆ witness e))
  calc
    _ = price e * ((((witness e).card - (witness e \ drop).card : ℕ) : ℝ) /
        ((witness e).card : ℝ)) := by ring
    _ ≤ price e * (H (witness e).card - H (witness e \ drop).card) :=
      mul_le_mul_of_nonneg_left hb (hp e he)
    _ = _ := mul_sub ..

end Ledger

theorem log_four_bounds : 0 ≤ Real.log 4 ∧ Real.log 4 ≤ 2 := by
  have h2 : Real.log (2 : ℝ) < 2 - 1 :=
    Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
  have hm : Real.log (4 : ℝ) = Real.log 2 + Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  exact ⟨(Real.log_pos (by norm_num)).le, by linarith⟩

end KSum

namespace KSum

namespace Physical

variable {V E : Type*} [DecidableEq E]

def active (F : Finset E) : E → Bool := fun e => decide (e ∈ F)

abbrev Reach (G : Network V E) (F : Finset E) :=
  G.Reach (active F)

variable (G : Network V E)

private theorem reach_trans {A : Finset E} {u v w : V}
    (huv : Reach G A u v) (hvw : Reach G A v w) : Reach G A u w :=
  Network.compose G huv hvw

private theorem reach_symm {A : Finset E} {u v : V} (h : Reach G A u v) : Reach G A v u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact reach_trans G (.tail .refl (G.adj_symm hstep)) ih

theorem reach_mono {A B : Finset E} (hab : A ⊆ B) {u v : V}
    (h : Reach G A u v) : Reach G B u v := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨e, hactive, hend⟩ := hstep
    exact .tail ih ⟨e, by simpa [active] using hab (by simpa [active] using hactive), hend⟩

private theorem reach_empty_eq {u v : V} (h : Reach G (∅ : Finset E) u v) : u = v := by
  induction h with
  | refl => rfl
  | tail _ hstep _ =>
    obtain ⟨e, he, _⟩ := hstep
    simp [active] at he

private theorem edge_reach {A : Finset E} {e : E} (he : e ∈ A) :
    Reach G A (G.ends e).1 (G.ends e).2 :=
  .tail .refl ⟨e, by simp [active, he], Or.inl (Prod.eta _)⟩

/-- A single insertion has only two possible cross-class directions. -/
theorem reach_insert_cases {A : Finset E} {e : E} {u v : V}
    (h : Reach G (insert e A) u v) :
    Reach G A u v ∨ (Reach G A u (G.ends e).1 ∧ Reach G A (G.ends e).2 v) ∨
      (Reach G A u (G.ends e).2 ∧ Reach G A (G.ends e).1 v) := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail v w _ hstep ih =>
    obtain ⟨d, hactive, hend⟩ := hstep
    have hd : d ∈ insert e A := by simpa [active] using hactive
    rcases Finset.mem_insert.mp hd with he | hda
    · subst d
      rcases hend with he | he
      · have hx : (G.ends e).1 = v := congrArg Prod.fst he
        have hy : (G.ends e).2 = w := congrArg Prod.snd he
        rw [← hx] at ih
        rw [← hy]
        rcases ih with huv | ⟨huv, _⟩ | ⟨huy, _⟩
        · exact Or.inr (Or.inl ⟨huv, .refl⟩)
        · exact Or.inr (Or.inl ⟨huv, .refl⟩)
        · exact Or.inl huy
      · have hx : (G.ends e).2 = v := congrArg Prod.snd he
        have hy : (G.ends e).1 = w := congrArg Prod.fst he
        rw [← hx] at ih
        rw [← hy]
        rcases ih with huv | ⟨huy, _⟩ | ⟨huv, _⟩
        · exact Or.inr (Or.inr ⟨huv, .refl⟩)
        · exact Or.inl huy
        · exact Or.inr (Or.inr ⟨huv, .refl⟩)
    · have hadj : G.Adj (active A) v w := ⟨d, by simp [active, hda], hend⟩
      rcases ih with hv | ⟨hx, hv⟩ | ⟨hy, hv⟩
      · exact Or.inl (.tail hv hadj)
      · exact Or.inr (Or.inl ⟨hx, .tail hv hadj⟩)
      · exact Or.inr (Or.inr ⟨hy, .tail hv hadj⟩)

theorem reach_insert_of_joined {A : Finset E} {e : E} {u v : V}
    (he : Reach G A (G.ends e).1 (G.ends e).2) (h : Reach G (insert e A) u v) : Reach G A u v := by
  rcases reach_insert_cases G h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h
  · exact reach_trans G (reach_trans G h1 he) h2
  · exact reach_trans G (reach_trans G h1 (reach_symm G he)) h2

/-- One representative per connected component that meets the declared terminals. -/
structure Representatives (A : Finset E) (T R : Finset V) : Prop where
  subset : R ⊆ T
  covers : ∀ t ∈ T, ∃ r ∈ R, Reach G A t r
  separate : ∀ r ∈ R, ∀ q ∈ R, Reach G A r q → r = q

def Quota (A : Finset E) (T : Finset V) (k : ℕ) : Prop :=
  ∃ R, Representatives G A T R ∧ R.card = k

/-- If every old terminal connection lifts, the image has no more terminal components. -/
theorem representative_card_le
    {E' : Type*} [DecidableEq E'] (G' : Network V E')
    {A : Finset E} {B : Finset E'} {T R S : Finset V}
    (r : Representatives G A T R) (s : Representatives G' B T S)
    (hmap : ∀ ⦃u v⦄, Reach G A u v → Reach G' B u v) : S.card ≤ R.card := by
  classical
  let select (x : V) (hx : x ∈ S) := Classical.choose (r.covers x (s.subset hx))
  have hselect (x : V) (hx : x ∈ S) :
      select x hx ∈ R ∧ Reach G A x (select x hx) :=
    Classical.choose_spec (r.covers x (s.subset hx))
  let f (x : V) := if hx : x ∈ S then select x hx else x
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    change x ∈ S at hx
    simpa [f, hx] using (hselect x hx).1
  · intro x hx y hy he
    change x ∈ S at hx
    change y ∈ S at hy
    have hxy : select x hx = select y hy := by simpa [f, hx, hy] using he
    have hr := (hselect y hy).2
    rw [← hxy] at hr
    exact s.separate x hx y hy (hmap (reach_trans G (hselect x hx).2 (reach_symm G hr)))

theorem quota_unique {A : Finset E} {T : Finset V} {a b : ℕ}
    (ha : Quota G A T a) (hb : Quota G A T b) : a = b := by
  obtain ⟨S, hs, hsa⟩ := ha
  obtain ⟨R, hr, hrb⟩ := hb
  have h₁ := representative_card_le G G hr hs (fun {_ _} h => h)
  have h₂ := representative_card_le G G hs hr (fun {_ _} h => h)
  omega

def JoinsRepresentatives (A : Finset E) (R : Finset V) (e : E) : Prop :=
  ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ Reach G A x (G.ends e).1 ∧ Reach G A (G.ends e).2 y

theorem representatives_insert {A : Finset E} {T R : Finset V} (e : E)
    (h : Representatives G A T R) :
    ∃ R', Representatives G (insert e A) T R' ∧
      (R'.card = R.card ∨ R'.card + 1 = R.card) ∧
      (JoinsRepresentatives G A R e → R'.card + 1 = R.card) := by
  classical
  by_cases hm : JoinsRepresentatives G A R e
  · obtain ⟨x, hx, y, hy, hxy, h₁, h₂⟩ := hm
    have hcard : (R.erase y).card + 1 = R.card := by
      rw [Finset.card_erase_of_mem hy]
      exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨y, hy⟩)
    refine ⟨R.erase y, ?_, Or.inr hcard, fun _ => hcard⟩
    have hsub : A ⊆ insert e A := Finset.subset_insert ..
    have hconn : Reach G (insert e A) x y :=
      reach_trans G (reach_mono G hsub h₁)
        (reach_trans G (edge_reach G (Finset.mem_insert_self ..)) (reach_mono G hsub h₂))
    constructor
    · exact (Finset.erase_subset _ _).trans h.subset
    · intro t ht
      obtain ⟨r, hr, htr⟩ := h.covers t ht
      by_cases he : r = y
      · subst r
        exact ⟨x, Finset.mem_erase.mpr ⟨hxy, hx⟩,
          reach_trans G (reach_mono G hsub htr) (reach_symm G hconn)⟩
      · exact ⟨r, Finset.mem_erase.mpr ⟨he, hr⟩, reach_mono G hsub htr⟩
    · intro a ha b hb hab
      obtain ⟨hay, ha⟩ := Finset.mem_erase.mp ha
      obtain ⟨hby, hb⟩ := Finset.mem_erase.mp hb
      rcases reach_insert_cases G hab with old | ⟨_, hyb⟩ | ⟨hay', _⟩
      · exact h.separate a ha b hb old
      · exact (hby (h.separate b hb y hy (reach_trans G (reach_symm G hyb) h₂))).elim
      · exact (hay (h.separate a ha y hy (reach_trans G hay' h₂))).elim
  · refine ⟨R, ?_, Or.inl rfl, fun hj => (hm hj).elim⟩
    constructor
    · exact h.subset
    · intro t ht
      obtain ⟨r, hr, htr⟩ := h.covers t ht
      exact ⟨r, hr, reach_mono G (Finset.subset_insert ..) htr⟩
    · intro a ha b hb hab
      by_contra hne
      rcases reach_insert_cases G hab with old | ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact hne (h.separate a ha b hb old)
      · exact hm ⟨a, ha, b, hb, hne, hl, hr⟩
      · exact hm ⟨b, hb, a, ha, fun he => hne he.symm, reach_symm G hr, reach_symm G hl⟩

theorem representatives_exist (A : Finset E) (T : Finset V) :
    ∃ R, Representatives G A T R := by
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨T, Finset.Subset.refl _, fun t ht => ⟨t, ht, .refl⟩,
      fun _ _ _ _ h => reach_empty_eq G h⟩
  | @insert e A _ ih =>
    obtain ⟨R, h⟩ := ih
    obtain ⟨R', h', _⟩ := representatives_insert G e h
    exact ⟨R', h'⟩

theorem quota_subset {F : Finset E} {T : Finset V} {k : ℕ} (ht : k ≤ T.card)
    (hF : ∃ r ≤ k, Quota G F T r) :
    ∃ A ⊆ F, Quota G A T k := by
  induction F using Finset.induction_on with
  | empty =>
    have hT : Quota G (∅ : Finset E) T T.card :=
      ⟨T, ⟨Finset.Subset.refl _, fun t ht' => ⟨t, ht', .refl⟩,
        fun _ _ _ _ h => reach_empty_eq G h⟩, rfl⟩
    obtain ⟨r, hr, h⟩ := hF
    have he := quota_unique G hT h
    have : k = T.card := by omega
    exact ⟨∅, Finset.Subset.refl _, this ▸ hT⟩
  | @insert e F _ ih =>
    obtain ⟨R, hR⟩ := representatives_exist G F T
    by_cases hk : R.card ≤ k
    · obtain ⟨A, hAF, hA⟩ := ih ⟨R.card, hk, R, hR, rfl⟩
      exact ⟨A, hAF.trans (Finset.subset_insert ..), hA⟩
    · obtain ⟨R', hR', h'⟩ := representatives_insert G e hR
      obtain ⟨r, hr, h⟩ := hF
      have he := quota_unique G h ⟨R', hR', rfl⟩
      have hm : R'.card = k := by rcases h'.1 with good | good <;> omega
      exact ⟨_, Finset.Subset.refl _, R', hR', hm⟩

/-- A graph on physical IDs has no cycles if every active edge is a bridge. -/
def Forest (A : Finset E) : Prop :=
  ∀ e ∈ A, ¬ Reach G (A.erase e) (G.ends e).1 (G.ends e).2

theorem Forest.mono {A B : Finset E} (h : Forest G B) (hab : A ⊆ B) : Forest G A := by
  intro e he hr
  apply h e (hab he)
  apply reach_mono G _ hr
  intro i hi
  obtain ⟨hne, hA⟩ := Finset.mem_erase.mp hi
  exact Finset.mem_erase.mpr ⟨hne, hab hA⟩

/-- A forest whose purchased edge endpoints are terminals has exact graphic rank. -/
theorem forest_card_quota (F : Finset E) (T : Finset V)
    (hf : Forest G F) (ends : ∀ e ∈ F, (G.ends e).1 ∈ T ∧ (G.ends e).2 ∈ T) :
    ∃ r, Quota G F T r ∧ r + F.card = T.card := by
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨T.card, ⟨T, ⟨Finset.Subset.refl _, fun t ht => ⟨t, ht, .refl⟩, ?_⟩, rfl⟩, by simp⟩
    exact fun _ _ _ _ h => reach_empty_eq G h
  | @insert e A he ih =>
    have hsub : A ⊆ insert e A := Finset.subset_insert ..
    obtain ⟨r, ⟨R, hR, hRcard⟩, hr⟩ :=
      ih (hf.mono G hsub) (fun i hi => ends i (hsub hi))
    obtain ⟨hx, hy⟩ := ends e (Finset.mem_insert_self ..)
    obtain ⟨a, ha, hxa⟩ := hR.covers _ hx
    obtain ⟨b, hb, hyb⟩ := hR.covers _ hy
    have hne : a ≠ b := by
      intro heq
      have hsep := hf e (Finset.mem_insert_self ..)
      rw [Finset.erase_insert he] at hsep
      rw [heq] at hxa
      exact hsep (reach_trans G hxa (reach_symm G hyb))
    obtain ⟨R', hR', _, hcount⟩ := representatives_insert G e hR
    have hc := hcount ⟨a, ha, b, hb, hne, reach_symm G hxa, hyb⟩
    refine ⟨R'.card, ⟨R', hR', rfl⟩, ?_⟩
    rw [Finset.card_insert_of_notMem he]
    omega

noncomputable def bill (price : E → ℝ) (A : Finset E) : ℝ := ∑ e ∈ A, price e

theorem full_quota_zero (T : Finset V) (price : E → ℝ) :
    Forest G (∅ : Finset E) ∧ Quota G ∅ T T.card ∧ bill price ∅ = 0 := by
  refine ⟨?_, ⟨T, ⟨Finset.Subset.refl _, fun t ht => ⟨t, ht, .refl⟩, ?_⟩, rfl⟩, by simp [bill]⟩
  · intro e he
    simp at he
  · exact fun _ _ _ _ h => reach_empty_eq G h

theorem recover_exact_forest {F : Finset E} {T : Finset V} {k : ℕ}
    (ht : k ≤ T.card) (hF : ∃ r ≤ k, Quota G F T r)
    (price : E → ℝ) (hp : ∀ e ∈ F, 0 ≤ price e) :
    ∃ A ⊆ F, Forest G A ∧ Quota G A T k ∧ bill price A ≤ bill price F := by
  classical
  obtain ⟨B, hBF, hB⟩ := quota_subset G ht hF
  let feasible := F.powerset.filter (fun A => Quota G A T k)
  have hn : feasible.Nonempty := ⟨B, by simp [feasible, hBF, hB]⟩
  obtain ⟨A, ha, hmin⟩ := Finset.exists_min_image feasible Finset.card hn
  have ha' : A ⊆ F ∧ Quota G A T k := by simpa [feasible] using ha
  refine ⟨A, ha'.1, ?_, ha'.2, Finset.sum_le_sum_of_subset_of_nonneg ha'.1 (fun e he _ => hp e he)⟩
  intro e he hreach
  have heq : insert e (A.erase e) = A := Finset.insert_erase he
  obtain ⟨R, hR, hcard⟩ := ha'.2
  have hquota : Quota G (A.erase e) T k := by
    refine ⟨R, ?_, hcard⟩
    constructor
    · exact hR.subset
    · intro t ht
      obtain ⟨r, hr, htr⟩ := hR.covers t ht
      rw [← heq] at htr
      exact ⟨r, hr, reach_insert_of_joined G hreach htr⟩
    · intro a ha b hb hab
      exact hR.separate a ha b hb (reach_mono G (Finset.erase_subset ..) hab)
  have hmem : A.erase e ∈ feasible := by
    simp [feasible, (Finset.erase_subset e A).trans ha'.1, hquota]
  have hc := hmin (A.erase e) hmem
  rw [Finset.card_erase_of_mem he] at hc
  have hpA := Finset.card_pos.mpr ⟨e, he⟩
  omega

theorem lift_witness_reach {W : Type*} [DecidableEq W] (abstract : Network V W)
    {S : Finset W} {F : Finset E}
    (paths : ∀ j ∈ S, Reach G F (abstract.ends j).1 (abstract.ends j).2) {u v : V}
    (h : Reach abstract S u v) : Reach G F u v := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨j, hj, hend⟩ := hstep
    have hj' : j ∈ S := by simpa [active] using hj
    have hwalk := paths j hj'
    rcases hend with he | he
    · exact reach_trans G ih (by simpa [he] using hwalk)
    · exact reach_trans G ih (by simpa [he] using reach_symm G hwalk)

theorem bill_union_le (price : E → ℝ) (F B : Finset E) (hp : ∀ e, 0 ≤ price e) :
    bill price (F ∪ B) ≤ bill price F + bill price B := by
  unfold bill
  have h := Finset.sum_union_inter (s₁ := F) (s₂ := B) (f := price)
  have hn : 0 ≤ ∑ e ∈ F ∩ B, price e := Finset.sum_nonneg (fun e _ => hp e)
  linarith

theorem bill_paths_le {I : Type*} (C : Finset I) (paths : I → Finset E)
    (price : E → ℝ) (hp : ∀ e, 0 ≤ price e) :
    bill price (C.biUnion paths) ≤ ∑ i ∈ C, bill price (paths i) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp [bill]
  | @insert i C hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    linarith [bill_union_le price (paths i) (C.biUnion paths) hp]

def Optimal (T : Finset V) (k : ℕ) (price : E → ℝ) (A : Finset E) : Prop :=
  Forest G A ∧ Quota G A T k ∧
    ∀ B, Forest G B → Quota G B T k → bill price A ≤ bill price B

theorem optimal_exists [Fintype E] {T : Finset V} {k : ℕ} (price : E → ℝ)
    (feasible : ∃ A, Forest G A ∧ Quota G A T k) :
    ∃ A, Optimal G T k price A := by
  classical
  let family := (Finset.univ : Finset E).powerset.filter (fun A => Forest G A ∧ Quota G A T k)
  obtain ⟨B, hB⟩ := feasible
  have hn : family.Nonempty := ⟨B, by simp [family, hB]⟩
  obtain ⟨A, ha, hmin⟩ := Finset.exists_min_image family (bill price) hn
  have ha' : Forest G A ∧ Quota G A T k := by simpa [family] using ha
  exact ⟨A, ha'.1, ha'.2, fun U hu hU => hmin U (by simp [family, hu, hU])⟩

theorem expand_and_recover {W I : Type*} [DecidableEq W] (abstract : Network V W)
    (S : Finset W) (T : Finset V) (k : ℕ) (ht : k ≤ T.card)
    (hs : Quota abstract S T k) (C : Finset I) (paths : I → Finset E)
    (price : E → ℝ) (hp : ∀ e, 0 ≤ price e) (quote : I → ℝ)
    (hq : ∀ i ∈ C, bill price (paths i) ≤ quote i)
    (lift : ∀ j ∈ S, Reach G (C.biUnion paths) (abstract.ends j).1 (abstract.ends j).2) :
    ∃ F ⊆ C.biUnion paths, Forest G F ∧ Quota G F T k ∧
      bill price F ≤ ∑ i ∈ C, quote i := by
  obtain ⟨R, hR, hcard⟩ := hs
  obtain ⟨R', hR'⟩ := representatives_exist G (C.biUnion paths) T
  have hc := representative_card_le abstract G hR hR'
    (fun {_ _} h => lift_witness_reach G abstract lift h)
  rw [hcard] at hc
  obtain ⟨F, hF, hf, hq', hb⟩ :=
    recover_exact_forest G ht ⟨R'.card, hc, R', hR', rfl⟩ price (fun e _ => hp e)
  exact ⟨F, hF, hf, hq', hb.trans ((bill_paths_le C paths price hp).trans (Finset.sum_le_sum hq))⟩

end Physical

end KSum

namespace KSum.Physical

variable {V E : Type*} [DecidableEq E]
variable (G : Network V E)

private theorem symmetric {A : Finset E} {x y : V} (h : Reach G A x y) : Reach G A y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact Network.compose G (.tail .refl (G.adj_symm hstep)) ih

private theorem uses_edge {A : Finset E} {e : E} (he : e ∈ A) :
    Reach G A (G.ends e).1 (G.ends e).2 :=
  .tail .refl ⟨e, by simp [active, he], Or.inl (Prod.eta _)⟩

/-- Forest insertion depends only on whether the new endpoints are already joined. -/
theorem forest_insert_iff {A : Finset E} {e : E} (he : e ∉ A) :
    Forest G (insert e A) ↔ Forest G A ∧ ¬ Reach G A (G.ends e).1 (G.ends e).2 := by
  refine ⟨fun h => ⟨h.mono G (Finset.subset_insert ..), ?_⟩, ?_⟩
  · have hh := h e (Finset.mem_insert_self ..)
    rwa [Finset.erase_insert he] at hh
  · rintro ⟨hf, hsep⟩ d hd
    rcases Finset.mem_insert.mp hd with rfl | hda
    · rwa [Finset.erase_insert he]
    · have hde : d ≠ e := fun h => he (h ▸ hda)
      rw [Finset.erase_insert_of_ne hde.symm]
      intro h
      rcases reach_insert_cases G h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact hf d hda h
      · exact hsep (Network.compose G
          (symmetric G (reach_mono G (Finset.erase_subset ..) h₁))
          (Network.compose G (uses_edge G hda)
            (symmetric G (reach_mono G (Finset.erase_subset ..) h₂))))
      · exact hsep (Network.compose G
          (reach_mono G (Finset.erase_subset ..) h₂)
          (Network.compose G (symmetric G (uses_edge G hda))
            (reach_mono G (Finset.erase_subset ..) h₁)))

/-- Augmentation holds also for separately labelled parallel edges and loops. -/
theorem forest_augment {T : Finset V} {A B : Finset E} (hA : Forest G A) (hB : Forest G B)
    (endsA : ∀ e ∈ A, (G.ends e).1 ∈ T ∧ (G.ends e).2 ∈ T)
    (endsB : ∀ e ∈ B, (G.ends e).1 ∈ T ∧ (G.ends e).2 ∈ T)
    (hcard : A.card < B.card) : ∃ e ∈ B, e ∉ A ∧ Forest G (insert e A) := by
  classical
  by_contra! hn
  have together (e : E) (he : e ∈ B) : Reach G A (G.ends e).1 (G.ends e).2 := by
    by_cases ha : e ∈ A
    · exact uses_edge G ha
    · by_contra hn'
      exact hn e he ha ((forest_insert_iff G ha).mpr ⟨hA, hn'⟩)
  have lifted {x y : V} (h : Reach G B x y) : Reach G A x y :=
    lift_witness_reach G G together h
  obtain ⟨a, ⟨R, hR, hRa⟩, ha⟩ := forest_card_quota G A T hA endsA
  obtain ⟨b, ⟨S, hS, hSb⟩, hb⟩ := forest_card_quota G B T hB endsB
  have hle := representative_card_le G G hS hR (fun {_ _} => lifted)
  omega

/-- Greedy cycle avoidance preserves all terminal connections, not just rank. -/
theorem forest_spanning (A : Finset E) :
    ∃ F ⊆ A, Forest G F ∧ ∀ x y, Reach G F x y ↔ Reach G A x y := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.rfl, fun e he => (Finset.notMem_empty e he).elim, fun _ _ => Iff.rfl⟩
  | @insert e A he ih =>
    obtain ⟨F, hFA, hf, hp⟩ := ih
    have lift {x y : V} (h : Reach G (insert e A) x y) : Reach G (insert e F) x y := by
      apply lift_witness_reach G G (S := insert e A)
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact uses_edge G (Finset.mem_insert_self ..)
        · exact reach_mono G (Finset.subset_insert ..) ((hp _ _).mpr (uses_edge G hi))
      · exact h
    by_cases joined : Reach G F (G.ends e).1 (G.ends e).2
    · have sub : F ⊆ insert e A := hFA.trans (Finset.subset_insert ..)
      exact ⟨F, sub, hf, fun _ _ => ⟨reach_mono G sub, fun h =>
        reach_insert_of_joined G joined (lift h)⟩⟩
    · have sub : insert e F ⊆ insert e A := Finset.insert_subset_insert _ hFA
      exact ⟨insert e F, sub, (forest_insert_iff G (fun h => he (hFA h))).mpr ⟨hf, joined⟩,
        fun _ _ => ⟨reach_mono G sub, lift⟩⟩

/-- Select an exact rank forest from a connected comparison menu. -/
theorem forest_trim_rank {A : Finset E} {T : Finset V} {k r : ℕ}
    (ends : ∀ e ∈ A, (G.ends e).1 ∈ T ∧ (G.ends e).2 ∈ T)
    (hk : r ≤ k) (hT : k ≤ T.card) (ha : Quota G A T r) :
    ∃ F ⊆ A, Forest G F ∧ F.card = T.card - k := by
  classical
  obtain ⟨F, hFA, hF, hreach⟩ := forest_spanning G A
  obtain ⟨R, hR, hrc⟩ := ha
  have hr : Quota G F T r := by
    refine ⟨R, ⟨hR.subset, ?_, ?_⟩, hrc⟩
    · intro t ht
      obtain ⟨u, hu, htu⟩ := hR.covers t ht
      exact ⟨u, hu, (hreach _ _).mpr htu⟩
    · intro u hu v hv huv
      exact hR.separate u hu v hv ((hreach _ _).mp huv)
  obtain ⟨v, hQuota, hcount⟩ := forest_card_quota G F T hF (fun e he => ends e (hFA he))
  have hh := quota_unique G hQuota hr
  have hc : T.card - k ≤ F.card := by omega
  obtain ⟨B, hbF, hB⟩ := Finset.exists_subset_card_eq hc
  exact ⟨B, hbF.trans hFA, hF.mono G hbF, hB⟩

end KSum.Physical

/- Common definitions for the component-count certificate. Each ordered pair
    indexes one witness. Copying an old endpoint pair is allowed after deleting it.
    The support of a witness is a set of physical edge IDs. -/
namespace KSum
open scoped BigOperators

variable {V E : Type} [DecidableEq V] [DecidableEq E]

def pairs (V : Type) : Network V (V × V) := ⟨id⟩

def tags (S : Finset (V × V)) (paths : (V × V) → Finset E) (e : E) : Finset (V × V) :=
  S.filter (fun j => e ∈ paths j)

def spans (G : Network V E) (S : Finset E) (K : Finset V) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, Physical.Reach G S u v

def inside (S : Finset (V × V)) (T : Finset V) : Prop :=
  ∀ j ∈ S, j.1 ∈ T ∧ j.2 ∈ T

def routed (G : Network V E) (S : Finset (V × V)) (paths : (V × V) → Finset E) : Prop :=
  ∀ j ∈ S, Physical.Reach G (paths j) j.1 j.2

def parts (T : Finset V) (p : V → V) : ℕ := (T.image p).card

def demand (T : Finset V) (k : ℕ) (p : V → V) : ℕ := parts T p - k

def contribution (T : Finset V) (k : ℕ) (p : V → V) (K : Finset V) : ℕ :=
  min (demand T k p) (parts K p - 1)

def induces (A : Finset (V × V)) (p : V → V) : Prop :=
  ∀ u v, p u = p v ↔ Physical.Reach (pairs V) A u v

end KSum
