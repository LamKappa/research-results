import RP.SF167.BandStart
/-! Price bands chosen by scanning nonempty layers. A jump over any
number of empty geometric layers costs just one new index. -/
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band


def gap : ℚ := 60000000000000000
def shifts : ℕ := 100000000

theorem gap_pos : 0 < gap := by norm_num [gap]
theorem gap_big : 1 ≤ gap := by norm_num [gap]
theorem shifts_pos : 0 < shifts := by norm_num [shifts]

structure Scale (p : V → ℚ) (S : Finset V) (j : V → ℕ) : Prop where
  pos : ∀ v ∈ S, 0 < p v
  order : ∀ v ∈ S, ∀ w ∈ S, j v < j w → p v ≤ p w
  one : ∀ v ∈ S, ∀ w ∈ S, j v = j w → p v ≤ gap * p w
  two : ∀ v ∈ S, ∀ w ∈ S, j v + 2 ≤ j w → gap * p v ≤ p w

omit [DecidableEq V] in
theorem Scale.sub {j : V → ℕ} (h : Scale p S j) (hs : T ⊆ S) : Scale p T j :=
  ⟨fun _ hv => h.pos _ (hs hv),
   fun _ hv _ hw => h.order _ (hs hv) _ (hs hw),
   fun _ hv _ hw => h.one _ (hs hv) _ (hs hw),
   fun _ hv _ hw => h.two _ (hs hv) _ (hs hw)⟩

theorem scales (hp : ∀ v ∈ S, 0 < p v) : ∃ j, Scale p S j ∧
    (∀ v ∈ S, j v < S.card) ∧ (∀ v ∈ S, 0 < j v → ∃ w ∈ S, gap * p w ≤ p v) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · exact ⟨fun _ => 0,⟨hp,by simp,by simp,by simp⟩,by simp⟩
    obtain ⟨x,hx,hmin⟩ := exists_min_image S p hn
    let T := S.filter fun v => p v ≤ gap*p x
    let R := S \ T
    have hT : x ∈ T := mem_filter.mpr ⟨hx,le_mul_of_one_le_left (hp _ hx).le gap_big⟩
    have he : R ⊂ S := sdiff_ssubset (filter_subset _ _) ⟨x,hT⟩
    obtain ⟨l,hL,h1,h2⟩ := ih R he (fun v hv => hp v (he.1 hv))
    let j v := if v ∈ T then 0 else l v + 1
    have d0 (v) (hv : v ∈ S) :
        (j v = 0 ∧ p v ≤ gap*p x) ∨
        (v ∈ R ∧ j v = l v + 1 ∧ gap*p x < p v) := by
      by_cases h : v ∈ T
      · exact Or.inl ⟨ite_eq_left h,(mem_filter.mp h).2⟩
      · exact Or.inr ⟨mem_sdiff.mpr ⟨hv,h⟩,ite_eq_right h,lt_of_not_ge
          (fun hz => h (mem_filter.mpr ⟨hv,hz⟩))⟩
    refine ⟨j,⟨hp,?_,?_,?_⟩,?_,?_⟩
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

end Band
end
end R67.Net
