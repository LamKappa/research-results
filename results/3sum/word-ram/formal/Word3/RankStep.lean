import Word3.RankMean

/-!
High rows split cells and test residuals.
Every later row tests residuals without splitting cells, including the D rows
which continue to split the three ordinary bucket families.
-/

namespace Word3.Rank
open Finset

variable {A M T : Type} {p d k K : ℕ} [hp : Fact p.Prime]
variable [Fintype M] {rows : M → Row p d}

def refineTag (tag : A → T) (x : A → Dig p d) (r : Row p d) (a : A) :=
  (tag a, r (x a))

section Bucket
variable [DecidableEq T]

def collisions [DecidableEq A] (s : Finset A) (tag : A → T) : Finset (A × A) :=
  (s ×ˢ s).filter fun a => a.1 ≠ a.2 ∧ tag a.1 = tag a.2

def aScore [DecidableEq A] (s : Finset A) (tag : A → T) : ℕ :=
  (collisions s tag).card

theorem aScore_le [DecidableEq A] (s : Finset A) (tag : A → T) :
    aScore s tag ≤ s.card ^ 2 := by
  unfold aScore collisions
  exact (card_filter_le _ _).trans (by rw [card_product, sq])

def removed [DecidableEq A] (s : Finset A) (tag : A → T) : Finset A :=
  (collisions s tag).image Prod.fst

theorem removed_card [DecidableEq A] (s : Finset A) (tag : A → T) :
    (removed s tag).card ≤ aScore s tag := card_image_le

theorem removed_subset [DecidableEq A] (s : Finset A) (tag : A → T) :
    removed s tag ⊆ s := by
  intro a ha
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
  exact (mem_product.mp (mem_filter.mp hr).1).1

theorem after_removal [DecidableEq A] (s : Finset A) (tag : A → T) :
    Set.InjOn tag ↑(s \ removed s tag) := by
  intro a ha b hb he
  by_contra h
  obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
  exact hn (mem_image.mpr ⟨(a,b),mem_filter.mpr
    ⟨mem_product.mpr ⟨ha,(mem_sdiff.mp hb).1⟩,h,he⟩,rfl⟩)

theorem collisions_step [DecidableEq A] (s : Finset A) (tag : A → T)
    (x : A → Dig p d) (r : Row p d) :
    collisions s (refineTag tag x r) =
      retained (collisions s tag) (fun a => x a.1 - x a.2) r := by
  ext a
  simp [collisions, refineTag, retained, sub_eq_zero, and_assoc]

theorem aScore_mean [DecidableEq A] (h : Balanced rows K) (hK : 1 ≤ K)
    (s : Finset A) (tag : A → T) {x : A → Dig p d} (hx : Set.InjOn x ↑s) :
    MeanBound p 1 (aScore s tag) (fun m => aScore s (refineTag tag x (rows m))) := by
  have hn : ∀ a ∈ collisions s tag, x a.1 - x a.2 ≠ 0 := by
    intro a ha
    obtain ⟨hmem,hne,_⟩ := mem_filter.mp ha
    obtain ⟨h1,h2⟩ := mem_product.mp hmem
    exact sub_ne_zero.mpr fun he => hne (hx h1 h2 he)
  unfold aScore
  simp_rw [collisions_step]
  simpa using mean_retained h hK (collisions s tag) (fun a => x a.1 - x a.2) (fun _ => 1) hn

omit hp in
theorem within_refined (s : Finset A) (tag : A → T) (x : A → Dig p d)
    (r : Row p d) {u : Fin k → A} (hu : u ∈ within s (refineTag tag x r) k) :
    u ∈ within s tag k ∧ Together (fun i => r (x (u i))) := by
  obtain ⟨hm,he⟩ := mem_within.mp hu
  exact ⟨mem_within.mpr ⟨hm, fun i j => congrArg Prod.fst (he i j)⟩,
    fun i j => congrArg Prod.snd (he i j)⟩

theorem bScore_mean (h : Balanced rows K) (hk : 0 < k) (hK : k ≤ K)
    (s : Finset A) (tag : A → T) (x : A → Dig p d) :
    MeanBound (p^k) p (bScore s x tag k)
      (fun m => bScore s x (refineTag tag x (rows m)) k) := by
  classical
  unfold bScore
  apply MeanBound.of_subsets _ _ _ (fun m _ hu => (within_refined _ _ _ _ hu).1)
  intro u _ hm
  have huv := (minors_pos_iff _ _).mp hm
  have hI : Fintype.card (Fin k) ≤ K := by simpa using hK
  refine le_trans ?_ (h.parametric hI huv (fun a _ => a) (univ.filter fun m =>
    u ∈ within s (refineTag tag x (rows m)) k) ?_)
  · rw [Fintype.card_fin]
  intro m hmem
  have he := (within_refined _ _ _ _ (mem_filter.mp hmem).2).2
  exact ⟨_, funext fun i => he i ⟨0,hk⟩⟩

end Bucket

section Cell
variable [DecidableEq T]

theorem cTarget_mean_high (h : Balanced rows K) (hk : 0 < k) (hK : 2*k ≤ K)
    (s : Finset A) (tag : A → T) (x w : A → Dig p d) :
    MeanBound (p^(2*k)) p (cTarget s x w tag k)
      (fun m => cTarget (retained s w (rows m)) x w (refineTag tag x (rows m)) k) := by
  classical
  unfold cTarget
  apply MeanBound.of_subsets _ _ _ (fun _ _ hu =>
    within_mono (filter_subset _ _) (within_refined _ _ _ _ hu).1)
  intro u _ hm
  have huv := (minors_pos_iff _ _).mp hm
  have hI : Fintype.card (Fin k ⊕ Fin k) ≤ K := by
    simpa [Fintype.card_sum,two_mul] using hK
  let shape (a : ZMod p) : Fin k ⊕ Fin k → ZMod p := Sum.elim (fun _ => a) (fun _ => 0)
  refine le_trans ?_ (h.parametric hI huv shape (univ.filter fun m =>
    u ∈ within (retained s w (rows m)) (refineTag tag x (rows m)) k) ?_)
  · simp [Fintype.card_sum,two_mul,retained]
  intro m hmem
  obtain ⟨hu,he⟩ := within_refined _ _ _ _ (mem_filter.mp hmem).2
  refine ⟨rows m (x (u ⟨0,hk⟩)), ?_⟩
  funext i
  cases i with
  | inl i => exact he i ⟨0,hk⟩
  | inr i => exact (mem_filter.mp ((mem_within.mp hu).1 i)).2

theorem cTarget_mean_low (h : Balanced rows K) (hK : k ≤ K)
    (s : Finset A) (tag : A → T) (x w : A → Dig p d) :
    MeanBound (p^k) 1 (cTarget s x w tag k)
      (fun m => cTarget (retained s w (rows m)) x w tag k) := by
  classical
  unfold cTarget
  apply MeanBound.of_subsets _ _ _ (fun _ => within_mono (filter_subset _ _))
  intro u _ hm
  have hw : LinearIndependent (ZMod p) (w ∘ u) :=
    ((minors_pos_iff _ _).mp hm).comp Sum.inr Sum.inr_injective
  have hI : Fintype.card (Fin k) ≤ K := by simpa using hK
  refine le_trans ?_ (h.zeros hI hw (univ.filter fun m =>
    u ∈ within (retained s w (rows m)) tag k) ?_)
  · simp [retained]
  intro m hmem i
  exact (mem_filter.mp ((mem_within.mp (mem_filter.mp hmem).2).1 i)).2

end Cell
end Word3.Rank
