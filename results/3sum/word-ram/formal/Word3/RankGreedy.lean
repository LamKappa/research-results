import Word3.RankMinor

/-!
Ordered tuples with repetition are the universe. These proofs count
the independent ones via a finite extension argument; no choice of a tuple is
required by the algorithm.
-/

namespace Word3.Rank
open Finset

variable {p d k : ℕ} [hp : Fact p.Prime]
variable {A V : Type}

def tuples (s : Finset A) (j : ℕ) : Finset (Fin j → A) :=
  Fintype.piFinset fun _ : Fin j => s

@[simp] theorem mem_tuples {s : Finset A} {j : ℕ} {u : Fin j → A} :
    u ∈ tuples s j ↔ ∀ i, u i ∈ s := Fintype.mem_piFinset

@[simp] theorem card_tuples (s : Finset A) (j : ℕ) : (tuples s j).card = s.card ^ j := by
  simp [tuples, Fintype.card_piFinset]

theorem tuples_mono {s t : Finset A} (h : s ⊆ t) (j : ℕ) : tuples s j ⊆ tuples t j :=
  fun _ hu => mem_tuples.mpr fun i => h (mem_tuples.mp hu i)

section Span
variable [AddCommGroup V] [Module (ZMod p) V] [DecidableEq V]

/-- The finite span is the image of exactly p^j coefficient tuples. -/
def smallSpan (p : ℕ) [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    [DecidableEq V] {j : ℕ} (v : Fin j → V) : Finset V :=
  univ.image fun c : Fin j → ZMod p => ∑ i, c i • v i

theorem mem_smallSpan {j : ℕ} {v : Fin j → V} {z : V} :
    z ∈ smallSpan p v ↔ z ∈ Submodule.span (ZMod p) (Set.range v) := by
  simp [smallSpan, Submodule.mem_span_range_iff_exists_fun]

theorem smallSpan_card {j : ℕ} (v : Fin j → V) (h : j ≤ k) :
    (smallSpan p v).card ≤ p ^ k := by
  unfold smallSpan
  apply card_image_le.trans
  rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact Nat.pow_le_pow_right hp.out.pos h

theorem span_filter_card {s : Finset A} {x : A → V} (hs : Set.InjOn x ↑s)
    {j : ℕ} (v : Fin j → V) (h : j ≤ k) :
    (s.filter fun r => x r ∈ smallSpan p v).card ≤ p ^ k := by
  apply le_trans _ (smallSpan_card v h)
  exact card_le_card_of_injOn x (fun _ hr => (mem_filter.mp hr).2)
    (hs.mono fun _ hr => (mem_filter.mp hr).1)

private theorem cons_indep {x : A → V} {j : ℕ} {u : Fin j → A}
    (hu : LinearIndependent (ZMod p) (x ∘ u)) {r : A}
    (hr : x r ∉ smallSpan p (x ∘ u)) :
    LinearIndependent (ZMod p) (x ∘ (Fin.cons r u : Fin (j+1) → A)) := by
  have he : x ∘ (Fin.cons r u : Fin (j+1) → A) = Fin.cons (x r) (x ∘ u) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [he]
  exact hu.finCons (mt mem_smallSpan.mpr hr)

end Span

section Bucket
variable {s : Finset A} {x : A → Dig p d}

noncomputable def independentTuples (s : Finset A) (x : A → Dig p d) (j : ℕ) :
    Finset (Fin j → A) := by
  classical
  exact (tuples s j).filter fun u => LinearIndependent (ZMod p) (x ∘ u)

theorem mem_independentTuples {j : ℕ} {u : Fin j → A} :
    u ∈ independentTuples s x j ↔ u ∈ tuples s j ∧ LinearIndependent (ZMod p) (x ∘ u) := by
  classical
  exact mem_filter

theorem independentTuples_many (hs : Set.InjOn x ↑s) (j : ℕ) (h : j ≤ k) :
    (s.card - p ^ k) ^ j ≤ (independentTuples s x j).card := by
  classical
  induction j with
  | zero =>
    rw [pow_zero]
    exact card_pos.mpr ⟨Fin.elim0, mem_independentTuples.mpr
      ⟨mem_tuples.mpr fun i => i.elim0, linearIndependent_empty_type⟩⟩
  | succ j ih =>
    let G := independentTuples s x j
    let ext (u : Fin j → A) := s.filter fun r => x r ∉ smallSpan p (x ∘ u)
    have hj : j ≤ k := Nat.le_of_succ_le h
    have he (u : Fin j → A) : s.card - p ^ k ≤ (ext u).card := by
      have bound := span_filter_card (p := p) hs (x ∘ u) hj
      have part := card_filter_add_card_filter_not (s := s) (fun r => x r ∈ smallSpan p (x ∘ u))
      unfold ext
      omega
    let pack : (Σ _ : Fin j → A, A) → Fin (j+1) → A := fun b => Fin.cons b.2 b.1
    have hi : Function.Injective pack := by
      rintro ⟨u,r⟩ ⟨u',r'⟩ heq
      have h0 : r = r' := by simpa [pack] using congrFun heq 0
      have h1 : u = u' := by
        funext i
        simpa [pack] using congrFun heq i.succ
      cases h0
      cases h1
      rfl
    calc
      _ = (s.card - p ^ k) ^ j * (s.card - p ^ k) := pow_succ _ _
      _ ≤ G.card * (s.card - p ^ k) := Nat.mul_le_mul_right _ (ih hj)
      _ = ∑ _u ∈ G, (s.card - p ^ k) := by simp
      _ ≤ ∑ u ∈ G, (ext u).card := sum_le_sum fun u _ => he u
      _ = (G.sigma ext).card := (card_sigma G ext).symm
      _ ≤ _ := by
        apply card_le_card_of_injOn pack _ hi.injOn
        rintro ⟨u, r⟩ hmem
        obtain ⟨hu, hr⟩ := mem_sigma.mp hmem
        obtain ⟨htu, hli⟩ := mem_independentTuples.mp hu
        obtain ⟨hrs, hfree⟩ := mem_filter.mp hr
        refine mem_independentTuples.mpr ⟨mem_tuples.mpr ?_, cons_indep hli hfree⟩
        intro i
        cases i using Fin.cases with
        | zero => exact hrs
        | succ i => exact mem_tuples.mp htu i

end Bucket

section Cell
variable [AddCommGroup V] [Module (ZMod p) V] [DecidableEq V]
variable {s : Finset A} {x w : A → Dig p d} {L : Dig p d →ₗ[ZMod p] V}

/-- The image under w may have repetitions; only the complete x labels need be
injective. The two exclusions are counted in the set of *different* w. -/
theorem simultaneous_greedy (hlabel : Set.InjOn (L ∘ x) ↑s)
    (hmany : 2 * p ^ k < (s.image w).card) (j : ℕ) (h : j ≤ k) :
    ∃ u ∈ tuples s j, LinearIndependent (ZMod p) (w ∘ u) ∧
      LinearIndependent (ZMod p) ((L ∘ x) ∘ u) := by
  classical
  induction j with
  | zero =>
    exact ⟨Fin.elim0, mem_tuples.mpr fun i => i.elim0,
      linearIndependent_empty_type, linearIndependent_empty_type⟩
  | succ j ih =>
    have hj := Nat.le_of_succ_le h
    obtain ⟨u, hu, hw, hx⟩ := ih hj
    let bad := s.filter fun r => (L ∘ x) r ∈ smallSpan p ((L ∘ x) ∘ u)
    have hc : bad.card ≤ p^k := span_filter_card hlabel _ hj
    have bound : (smallSpan p (w ∘ u) ∪ bad.image w).card < (s.image w).card :=
      lt_of_le_of_lt ((card_union_le _ _).trans
        ((Nat.add_le_add (smallSpan_card _ hj) (card_image_le.trans hc)).trans (two_mul _).ge)) hmany
    obtain ⟨_, hm, hf⟩ := exists_mem_notMem_of_card_lt_card bound
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hm
    have h1 : w r ∉ smallSpan p (w ∘ u) := fun h' => hf (mem_union_left _ h')
    have h2 : (L ∘ x) r ∉ smallSpan p ((L ∘ x) ∘ u) := fun h' =>
      hf (mem_union_right _ (mem_image_of_mem w (show r ∈ bad from mem_filter.mpr ⟨hr,h'⟩)))
    refine ⟨Fin.cons r u, mem_tuples.mpr ?_, cons_indep hw h1, cons_indep hx h2⟩
    intro i
    cases i using Fin.cases with
    | zero => exact hr
    | succ i => exact mem_tuples.mp hu i

omit [DecidableEq V] in
/-- Apply the full label map first, then use independence of the residuals. -/
theorem columns_indep {u : Fin k → A} (hw : LinearIndependent (ZMod p) (w ∘ u))
    (hx : LinearIndependent (ZMod p) ((L ∘ x) ∘ u)) (hz : ∀ i, L (w (u i)) = 0) :
    LinearIndependent (ZMod p) (Sum.elim (x ∘ u) (w ∘ u)) := by
  rw [Fintype.linearIndependent_iff] at hw hx ⊢
  intro c h
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at h
  have hl := congrArg L h
  simp only [map_add, map_sum, map_smul, hz, smul_zero, sum_const_zero, add_zero, map_zero] at hl
  have hc := hx (fun i => c (.inl i)) hl
  simp only [hc, zero_smul, sum_const_zero, zero_add] at h
  exact fun
    | .inl i => hc i
    | .inr i => hw (fun i => c (.inr i)) h i

theorem many_implies_minor (hlabel : Set.InjOn (L ∘ x) ↑s)
    (hz : ∀ r ∈ s, L (w r) = 0) (hmany : 2 * p ^ k < (s.image w).card) :
    ∃ u ∈ tuples s k, ∃ z : Frame d (k+k),
      (minor finSumFinEquiv (Sum.elim (x ∘ u) (w ∘ u)) z).det ≠ 0 := by
  obtain ⟨u, hu, hw, hx⟩ := simultaneous_greedy hlabel hmany k le_rfl
  exact ⟨u, hu, exists_minor_of_indep _ (columns_indep hw hx
    (fun i => hz _ (mem_tuples.mp hu i)))⟩

end Cell
end Word3.Rank
