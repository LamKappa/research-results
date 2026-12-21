import Word3.RankGreedy

/-!
The unnormalised integer scores count ordered tuples,
with one contribution for every nonzero minor. The label of a cell never
acquires a low coordinate. Low rows only remove records from that cell.
-/

namespace Word3.Rank
open Finset
variable {A B T V : Type} {p d k : ℕ} [Fact p.Prime]

/-- All k labels agree, without choosing a label when k=0. -/
def Together (t : Fin k → T) : Prop := ∀ i j, t i = t j

instance instDecidableTogether [DecidableEq T] (t : Fin k → T) : Decidable (Together t) := by
  unfold Together
  infer_instance

def fiber [DecidableEq T] (s : Finset A) (f : A → T) (e : T) :=
  s.filter fun r => f r = e

/-- The tuple universe is explicit. An efficient grouping identity for this
score is proved separately, so no algorithm has to list the tuple universe. -/
def within [DecidableEq T] (s : Finset A) (f : A → T) (k : ℕ) :=
  (tuples s k).filter fun u => Together (f ∘ u)

@[simp] theorem mem_within [DecidableEq T] {s : Finset A} {f : A → T} {u : Fin k → A} :
    u ∈ within s f k ↔ (∀ i, u i ∈ s) ∧ Together (f ∘ u) := by
  simp [within]

theorem local_le_within [DecidableEq T] {s t : Finset A} {f : A → T} {e : T}
    (h : s ⊆ fiber t f e) (m : (Fin k → A) → ℕ) :
    ∑ u ∈ tuples s k, m u ≤ ∑ u ∈ within t f k, m u := by
  apply sum_le_sum_of_subset
  intro u hu
  have hs (i : Fin k) : u i ∈ t ∧ f (u i) = e := mem_filter.mp (h (mem_tuples.mp hu i))
  exact mem_within.mpr ⟨fun i => (hs i).1, fun i j => (hs i).2.trans (hs j).2.symm⟩

theorem within_mono [DecidableEq T] {s t : Finset A} {f : A → T} (h : s ⊆ t) :
    within s f k ⊆ within t f k := by
  intro u hu
  obtain ⟨h1,h2⟩ := mem_within.mp hu
  exact mem_within.mpr ⟨fun i => h (h1 i), h2⟩

theorem within_card_le [DecidableEq T] (s : Finset A) (f : A → T) (k : ℕ) :
    (within s f k).card ≤ s.card ^ k := by
  unfold within
  exact (card_filter_le _ _).trans (card_tuples _ _).le

section B
variable [DecidableEq T]

def bScore (s : Finset A) (x : A → Dig p d) (tag : A → T) (k : ℕ) : ℕ :=
  ∑ u ∈ within s tag k, minors (Equiv.refl _) (x ∘ u)

theorem bScore_le (s : Finset A) (x : A → Dig p d) (tag : A → T) (k : ℕ) :
    bScore s x tag k ≤ s.card ^ k * d.choose k := by
  unfold bScore
  apply le_trans (sum_le_card_nsmul _ _ _ (fun u _ => minors_le _ _))
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (within_card_le _ _ _)

/-- Integer form of the per-bucket length guarantee used in (10). -/
theorem bucket_power_le {s : Finset A} {x : A → Dig p d} (hx : Set.InjOn x ↑s)
    (tag : A → T) (e : T) (k : ℕ) :
    ((fiber s tag e).card - p ^ k) ^ k ≤ bScore s x tag k := by
  let t := fiber s tag e
  let m (u : Fin k → A) := minors (Equiv.refl _) (x ∘ u)
  have ht : Set.InjOn x ↑t := hx.mono fun _ hr => (mem_filter.mp hr).1
  calc
    _ ≤ (independentTuples t x k).card := independentTuples_many ht k le_rfl
    _ = ∑ _ ∈ independentTuples t x k, 1 := card_eq_sum_ones _
    _ ≤ ∑ u ∈ independentTuples t x k, m u :=
      sum_le_sum fun u hu => (minors_pos_iff _ _).mpr (mem_independentTuples.mp hu).2
    _ ≤ ∑ u ∈ tuples t k, m u :=
      sum_le_sum_of_subset fun _ hu => (mem_independentTuples.mp hu).1
    _ ≤ bScore s x tag k := local_le_within (e := e) (Subset.refl _) m

theorem bucket_length_le {s : Finset A} {x : A → Dig p d} (hx : Set.InjOn x ↑s)
    (tag : A → T) (e : T) (hk : 0 < k) {b : ℕ} (hb : bScore s x tag k ≤ b ^ k) :
    (fiber s tag e).card ≤ p ^ k + b := by
  have h := (bucket_power_le hx tag e k).trans hb
  have h' : (fiber s tag e).card - p ^ k ≤ b :=
    (Nat.pow_le_pow_iff_left hk.ne').mp h
  omega

end B

section C

def columns (x w : A → Dig p d) (u : Fin k → A) : (Fin k ⊕ Fin k) → Dig p d :=
  Sum.elim (x ∘ u) (w ∘ u)

def cLocal (s : Finset A) (x w : A → Dig p d) (k : ℕ) : ℕ :=
  ∑ u ∈ tuples s k, minors finSumFinEquiv (columns x w u)

def cTarget [DecidableEq T] (s : Finset A) (x w : A → Dig p d) (tag : A → T) (k : ℕ) : ℕ :=
  ∑ u ∈ within s tag k, minors finSumFinEquiv (columns x w u)

theorem cTarget_le [DecidableEq T] (s : Finset A) (x w : A → Dig p d) (tag : A → T) (k : ℕ) :
    cTarget s x w tag k ≤ s.card ^ k * d.choose (2*k) := by
  unfold cTarget
  apply le_trans (sum_le_card_nsmul _ _ _ (fun u _ => minors_le _ _))
  rw [smul_eq_mul, two_mul]
  exact Nat.mul_le_mul_right _ (within_card_le _ _ _)

theorem cTarget_mono [DecidableEq T] {s t : Finset A} (h : s ⊆ t)
    (x w : A → Dig p d) (tag : A → T) (k : ℕ) :
    cTarget s x w tag k ≤ cTarget t x w tag k :=
  sum_le_sum_of_subset (within_mono h)

theorem cLocal_le [DecidableEq T] {s t : Finset A} {tag : A → T} {e : T}
    (h : s ⊆ fiber t tag e) (x w : A → Dig p d) (k : ℕ) :
    cLocal s x w k ≤ cTarget t x w tag k := local_le_within h _

theorem cLocal_short (s : Finset A) (x w : A → Dig p d) (h : d < 2*k) :
    cLocal s x w k = 0 := by
  rw [two_mul] at h
  exact sum_eq_zero fun _ _ => minors_eq_zero_of_short _ _ h

variable [AddCommGroup V] [Module (ZMod p) V] [DecidableEq V]
variable {s : Finset A} {x w : A → Dig p d} {L : Dig p d →ₗ[ZMod p] V}

/-- The support of the *residual vectors*, not the number of records. -/
theorem terminal_support (hlabel : Set.InjOn (L ∘ x) ↑s)
    (hz : ∀ r ∈ s, L (w r) = 0) (hc : cLocal s x w k = 0) :
    (s.image w).card ≤ 2 * p ^ k := by
  by_contra! h
  obtain ⟨u,hu,z,hm⟩ := many_implies_minor hlabel hz h
  have hm' : 0 < minors finSumFinEquiv (columns x w u) :=
    card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_univ _,hm⟩⟩
  exact (lt_irrefl 0) (hc ▸ (show 0 < cLocal s x w k from
    hm'.trans_le (single_le_sum (f := fun v => minors finSumFinEquiv (columns x w v)) (fun _ _ => Nat.zero_le _) hu)))

theorem terminal_short (hlabel : Set.InjOn (L ∘ x) ↑s)
    (hz : ∀ r ∈ s, L (w r) = 0) (h : d < 2*k) :
    (s.image w).card ≤ 2 * p ^ k := terminal_support hlabel hz (cLocal_short _ _ _ h)

/-- Any value determined by the residual has at most the same support.
In the final decoder this value is the sum of squares of the signed digit differences. -/
theorem terminal_image [DecidableEq B] (hlabel : Set.InjOn (L ∘ x) ↑s)
    (hz : ∀ r ∈ s, L (w r) = 0) (hc : cLocal s x w k = 0) (f : Dig p d → B) :
    (s.image (f ∘ w)).card ≤ 2 * p ^ k := by
  rw [← image_image]
  exact card_image_le.trans (terminal_support hlabel hz hc)

end C

section Pairs
variable [AddCommGroup V] [Module (ZMod p) V] [DecidableEq V]

def first (x : A → Dig p d) (r : A × B) := x r.1
def residual (x : A → Dig p d) (y : B → Dig p d) (z : Dig p d) (r : A × B) :=
  x r.1 + y r.2 - z

def kept (a : Finset A) (b : Finset B) (x : A → Dig p d) (y : B → Dig p d)
    (z : Dig p d) (L : Dig p d →ₗ[ZMod p] V) :=
  (a ×ˢ b).filter fun r => L (residual x y z r) = 0

variable {a a' : Finset A} {b b' : Finset B} {x : A → Dig p d} {y : B → Dig p d}
variable {z : Dig p d} {L : Dig p d →ₗ[ZMod p] V}

@[simp] theorem mem_kept {r : A × B} :
    r ∈ kept a b x y z L ↔ (r.1 ∈ a ∧ r.2 ∈ b) ∧ L (residual x y z r) = 0 := by
  simp [kept]

theorem kept_mono (ha : a' ⊆ a) (hb : b' ⊆ b) :
    kept a' b' x y z L ⊆ kept a b x y z L := by
  intro r hr
  obtain ⟨⟨h1,h2⟩,h3⟩ := mem_kept.mp hr
  exact mem_kept.mpr ⟨⟨ha h1,hb h2⟩,h3⟩

omit [DecidableEq V] in
theorem full_label_injective {s : Finset (A × B)} (ha : Set.InjOn (L ∘ x) ↑a)
    (hb : Set.InjOn (L ∘ y) ↑b) (hs : ∀ r ∈ s, (r.1 ∈ a ∧ r.2 ∈ b) ∧
      L (residual x y z r) = 0) :
    Set.InjOn (L ∘ first (B := B) x) ↑s := by
  intro r hr r' hr' he
  obtain ⟨⟨h1,h2⟩, h3⟩ := hs r hr
  obtain ⟨⟨h1',h2'⟩, h3'⟩ := hs r' hr'
  have hfst : r.1 = r'.1 := ha h1 h1' he
  simp only [residual, map_sub, map_add, hfst, sub_eq_zero] at h3 h3'
  exact Prod.ext hfst (hb h2 h2' (add_left_cancel (h3.trans h3'.symm)))

/-- Use the score *before deletion*. The surviving sources can be arbitrary
subsets on which the full labels are collision-free. -/
theorem kept_cell_support [DecidableEq T] (ha : a' ⊆ a) (hb : b' ⊆ b)
    (ha' : Set.InjOn (L ∘ x) ↑a') (hb' : Set.InjOn (L ∘ y) ↑b')
    (tag : A × B → T) (e : T)
    (hc : cTarget (kept a b x y z L) (first x) (residual x y z) tag k = 0) :
    ((fiber (kept a' b' x y z L) tag e).image (residual x y z)).card ≤ 2*p^k := by
  let s := fiber (kept a' b' x y z L) tag e
  have hs : ∀ r ∈ s, (r.1 ∈ a' ∧ r.2 ∈ b') ∧ L (residual x y z r) = 0 :=
    fun _ hr => mem_kept.mp (mem_filter.mp hr).1
  apply terminal_support (full_label_injective ha' hb' hs) (fun r hr => (hs r hr).2)
  apply Nat.eq_zero_of_le_zero
  refine le_trans ?_ hc.le
  exact cLocal_le (e := e) (fun _ hr =>
    mem_filter.mpr ⟨kept_mono ha hb (mem_filter.mp hr).1,(mem_filter.mp hr).2⟩) _ _ _

end Pairs
end Word3.Rank
