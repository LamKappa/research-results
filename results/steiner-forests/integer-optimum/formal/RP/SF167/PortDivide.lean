import RP.SF167.PublicBands
namespace R67.Parcel.Dispatch
noncomputable section
open Finset Bucket
open scoped Classical
variable {V : Type} [DecidableEq V] {S T R X U L H A : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : V} {p : V → ℚ}
    {j : V → ℕ} {k m n : ℕ} {C : Dial}

/-- Every nontrivial separator on a strictly positive band is a prefix
in actual price order. -/
def lower (p : V → ℚ) (S : Finset V) (x : V) := S.filter fun y => p y ≤ p x

def cuts (C : Dial) (p : V → ℚ) (S : Finset V) :=
  (S.image (lower p S)).filter (fun L =>
    L ⊂ S ∧ ∀ v ∈ L, ∀ w ∈ S \ L, (gap C) * p v ≤ p w)

def below (C : Dial) (p : V → ℚ) (S : Finset V) := (cuts C p S).biUnion id

theorem gap_strict (h : 0 < a) : a < (gap C) * a := by
  have hh := mul_le_mul_of_nonneg_right (gap_parts C).1 h.le
  linarith only [hh,h]

theorem contained (hp : ∀ x ∈ S, 0 < p x) (ha : A ⊂ S)
    (he : ∀ x ∈ A, ∀ y ∈ S \ A, (gap C) * p x ≤ p y) : A ⊆ below C p S := by
  intro x hx
  obtain ⟨v,hv,hm⟩ := exists_max_image A p ⟨x,hx⟩
  have h : lower p S v = A := by
    ext y
    constructor
    · intro hy
      obtain ⟨hs,hl⟩ := mem_filter.mp hy
      by_contra hn
      exact (gap_strict (C:=C) (hp _ (ha.1 hv))).not_ge ((he _ hv _ (mem_sdiff.mpr ⟨hs,hn⟩)).trans hl)
    intro hy
    exact mem_filter.mpr ⟨ha.1 hy,hm y hy⟩
  exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_image.mpr ⟨v,ha.1 hv,h⟩,ha,he⟩,hx⟩

theorem lower_subset (p : V → ℚ) (S : Finset V) : below C p S ⊆ S := by
  intro x hx
  obtain ⟨A,ha,h⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp ha).2.1.1 h

theorem strict (C : Dial) (hp : ∀ x ∈ S, 0 < p x) (hn : S.Nonempty) : below C p S ⊂ S := by
  refine ⟨lower_subset (C:=C) _ _,?_⟩
  intro h
  obtain ⟨x,hx,hm⟩ := exists_max_image S p hn
  obtain ⟨A,ha,he⟩ := mem_biUnion.mp (h hx)
  obtain ⟨_,hs,ht⟩ := mem_filter.mp ha
  obtain ⟨y,hy⟩ := sdiff_nonempty.mpr hs.2
  exact (gap_strict (C:=C) (hp x hx)).not_ge ((ht _ he _ hy).trans (hm _ (mem_sdiff.mp hy).1))

theorem well_separated (p : V → ℚ) (S : Finset V) :
    Far C p (below C p S) (S \ below C p S) := by
  refine ⟨disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx),?_⟩
  intro x hx y hy
  obtain ⟨A,ha,he⟩ := mem_biUnion.mp hx
  have h1 : y ∉ A := fun h => (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨_,ha,h⟩)
  exact (mem_filter.mp ha).2.2 _ he _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,h1⟩)

theorem indivisible (hp : ∀ x ∈ S, 0 < p x) : ¬Separate C p (S \ below C p S) := by
  rintro ⟨A,hA,hn,hh⟩
  have h1 : below C p S ∪ A ⊂ S := by
    refine ⟨union_subset (lower_subset (C:=C) _ _) (hA.1.trans sdiff_subset),?_⟩
    intro h
    exact hA.2 (fun y hy => (mem_union.mp (h (mem_sdiff.mp hy).1)).resolve_left (mem_sdiff.mp hy).2)
  have h2 (x) (hx : x ∈ below C p S ∪ A) (y) (hy : y ∈ S \ (below C p S ∪ A)) :
      (gap C) * p x ≤ p y := by
    obtain ⟨hy',hny⟩ := mem_sdiff.mp hy
    have h3 : y ∈ S \ below C p S := mem_sdiff.mpr ⟨hy',fun h => hny (mem_union_left _ h)⟩
    rcases mem_union.mp hx with h|h
    · exact (well_separated (C:=C) _ _).2 _ h _ h3
    exact hh _ h _ (mem_sdiff.mpr ⟨h3,fun h => hny (mem_union_right _ h)⟩)
  obtain ⟨x,hx⟩ := hn
  exact (mem_sdiff.mp (hA.1 hx)).2 (contained hp h1 h2 (mem_union_right _ hx))

def labels (C : Dial) (p : V → ℚ) : ℕ → Finset V → V → ℕ
  | 0,_ => fun _ => 0
  | n+1,S => if ht : S.Nonempty then
      let vmin := (S.image p).min' (ht.image p)
      let B := S.filter fun v => p v ≤ (gap C)*vmin
      let l := labels C p n (S \ B)
      fun v => if v ∈ B then 0 else l v + 1
    else fun _ => 0

theorem labels_ok (C : Dial) (hp : ∀ v ∈ S, 0 < p v) (hn : S.card ≤ n) :
    let j := labels C p n S
    Scale C p S j ∧ (∀ v ∈ S, j v < S.card) ∧
    (∀ v ∈ S, 0 < j v → ∃ w ∈ S, (gap C) * p w ≤ p v) := by
  induction n generalizing S with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    rw [he]
    exact ⟨⟨by simp,by simp,by simp,by simp⟩,by simp⟩
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn'
    · exact ⟨⟨hp,by simp,by simp,by simp⟩,by simp⟩
    obtain ⟨x,hx,hmin⟩ := exists_min_image S p hn'
    let T := S.filter fun v => p v ≤ (gap C)*p x
    let R := S \ T
    have hT : x ∈ T := mem_filter.mpr ⟨hx,le_mul_of_one_le_left (hp _ hx).le (gap_big C)⟩
    have he : R ⊂ S := sdiff_ssubset (filter_subset _ _) ⟨x,hT⟩
    let l := labels C p n R
    obtain ⟨hL,h1,h2⟩ := ih (S:=R) (fun v hv => hp v (he.1 hv))
      (Nat.le_of_lt_succ ((card_lt_card he).trans_le hn))
    change Scale C p R l at hL
    change ∀ v ∈ R, l v < R.card at h1
    change ∀ v ∈ R, 0 < l v → ∃ w ∈ R, (gap C) * p w ≤ p v at h2
    let j v := if v ∈ T then 0 else l v + 1
    have hm : (S.image p).min' (hn'.image p) = p x := by
      refine le_antisymm (min'_le _ _ (mem_image_of_mem p hx)) (le_min' _ _ _ ?_)
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      exact hmin _ hv
    rw [show labels C p (n+1) S = j by rw [labels,dite_eq_left hn'];simp only [hm];rfl]
    have d0 (v) (hv : v ∈ S) :
        (j v = 0 ∧ p v ≤ (gap C)*p x) ∨
        (v ∈ R ∧ j v = l v + 1 ∧ (gap C)*p x < p v) := by
      by_cases h : v ∈ T
      · exact Or.inl ⟨ite_eq_left h,(mem_filter.mp h).2⟩
      · exact Or.inr ⟨mem_sdiff.mpr ⟨hv,h⟩,ite_eq_right h,lt_of_not_ge
          (fun hz => h (mem_filter.mpr ⟨hv,hz⟩))⟩
    refine ⟨⟨hp,?_,?_,?_⟩,?_,?_⟩
    · intro v hv w hw h
      rcases d0 v hv with ⟨a,b⟩|⟨hR,a,b⟩ <;> rcases d0 w hw with ⟨c,d⟩|⟨hB,c,d⟩
      · omega
      · exact b.trans d.le
      · omega
      · exact hL.order _ hR _ hB (by omega)
    · intro v hv w hw h
      rcases d0 v hv with ⟨a,b⟩|⟨hR,a,b⟩ <;> rcases d0 w hw with ⟨c,d⟩|⟨hB,c,d⟩
      · exact b.trans (mul_le_mul_of_nonneg_left (hmin _ hw) (gap_pos C).le)
      · omega
      · omega
      · exact hL.one _ hR _ hB (by omega)
    · intro v hv w hw h
      rcases d0 v hv with ⟨a,b⟩|⟨hR,a,b⟩ <;> rcases d0 w hw with ⟨c,d⟩|⟨hB,c,d⟩
      · omega
      · obtain ⟨u,hu,hu'⟩ := h2 _ hB (by omega)
        have hl' : (gap C)*p x < p u := lt_of_not_ge
          (fun hz => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨he.1 hu,hz⟩))
        exact (mul_le_mul_of_nonneg_left (b.trans hl'.le) (gap_pos C).le).trans hu'
      · omega
      · exact hL.two _ hR _ hB (by omega)
    · intro v hv
      have hlt := card_lt_card he
      rcases d0 v hv with ⟨a,_⟩|⟨hR,a,_⟩
      · omega
      · have := h1 _ hR; omega
    · intro v hv h
      rcases d0 v hv with ⟨a,_⟩|⟨_,a,b⟩
      · omega
      · exact ⟨x,hx,b.le⟩



end
end R67.Parcel.Dispatch
