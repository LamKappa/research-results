import RP.SF167.DeskPush
namespace R67.Net.Band
noncomputable section
open Finset
open scoped Classical
open Collection ForestDP
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p q : V → ℚ} {k m n : ℕ}
namespace Desk
variable {h f e : Claim V E}

variable {t₀ : Table g N p L} {m₀ u₀ : V → V → ℚ} {f₀ : V → V → Claim V E}
  {w₀ : List (V × V)} {τ : List V}

variable {j : V → ℕ} {d₀ d₁ : Printed V E}


def labels (p : V → ℚ) : ℕ → Finset V → V → ℕ
  | 0,_ => fun _ => 0
  | n+1,S => if ht : S.Nonempty then
      let vmin := (S.image p).min' (ht.image p)
      let B := S.filter fun v => p v ≤ gap*vmin
      let l := labels p n (S \ B)
      fun v => if v ∈ B then 0 else l v + 1
    else fun _ => 0

omit [Fintype V] in
theorem labels_ok (hp : ∀ v ∈ S, 0 < p v) (hn : S.card ≤ n) :
    let j := labels p n S
    Scale p S j ∧ (∀ v ∈ S, j v < S.card) ∧
    (∀ v ∈ S, 0 < j v → ∃ w ∈ S, gap * p w ≤ p v) := by
  induction n generalizing S with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    rw [he]
    exact ⟨⟨by simp,by simp,by simp,by simp⟩,by simp⟩
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn'
    · exact ⟨⟨hp,by simp,by simp,by simp⟩,by simp⟩
    obtain ⟨x,hx,hmin⟩ := exists_min_image S p hn'
    let T := S.filter fun v => p v ≤ gap*p x
    let R := S \ T
    have hT : x ∈ T := mem_filter.mpr ⟨hx,le_mul_of_one_le_left (hp _ hx).le gap_big⟩
    have he : R ⊂ S := sdiff_ssubset (filter_subset _ _) ⟨x,hT⟩
    let l := labels p n R
    obtain ⟨hL,h1,h2⟩ := ih (S:=R) (fun v hv => hp v (he.1 hv))
      (Nat.le_of_lt_succ ((card_lt_card he).trans_le hn))
    change Scale p R l at hL
    change ∀ v ∈ R, l v < R.card at h1
    change ∀ v ∈ R, 0 < l v → ∃ w ∈ R, gap * p w ≤ p v at h2
    let j v := if v ∈ T then 0 else l v + 1
    have hm : (S.image p).min' (hn'.image p) = p x := by
      refine le_antisymm (min'_le _ _ (mem_image_of_mem p hx)) (le_min' _ _ _ ?_)
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      exact hmin _ hv
    rw [show labels p (n+1) S = j by rw [labels,dite_eq_left hn'];simp only [hm];rfl]
    have d0 (v) (hv : v ∈ S) :
        (j v = 0 ∧ p v ≤ gap*p x) ∨
        (v ∈ R ∧ j v = l v + 1 ∧ gap*p x < p v) := by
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
      · exact b.trans (mul_le_mul_of_nonneg_left (hmin _ hw) gap_pos.le)
      · omega
      · omega
      · exact hL.one _ hR _ hB (by omega)
    · intro v hv w hw h
      rcases d0 v hv with ⟨a,b⟩|⟨hR,a,b⟩ <;> rcases d0 w hw with ⟨c,d⟩|⟨hB,c,d⟩
      · omega
      · obtain ⟨u,hu,hu'⟩ := h2 _ hB (by omega)
        have hl' : gap*p x < p u := lt_of_not_ge
          (fun hz => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨he.1 hu,hz⟩))
        exact (mul_le_mul_of_nonneg_left (b.trans hl'.le) gap_pos.le).trans hu'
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


end Desk
end
end R67.Net.Band
