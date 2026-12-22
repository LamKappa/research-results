import RP.SF167.StableStep
namespace R67.Split
noncomputable section
open Finset
open scoped Classical
variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E T M R D : Finset I} {A B S Y : Finset V} {r x y : V} {i : I}
    {p d : V → ℚ} {w : I → ℚ} {t : ℚ}


def award (Y : Finset V) (t : ℚ) (d : V → ℚ) (x : V) :=
  d x + if x ∈ Y then t else 0

omit [DecidableEq I] in
theorem sum_award (hs : S ⊆ Y) (t : ℚ) (d : V → ℚ) :
    ∑ x ∈ S, award Y t d x = (∑ x ∈ S, d x) + (S.card:ℚ)*t := by
  have he (x) (hx : x ∈ S) : award Y t d x = d x+t := by simp [award,hs hx]
  rw [sum_congr rfl he, sum_add_distrib,sum_const,nsmul_eq_mul]

namespace Discount
variable (h : Discount s E M A p w r D t)
include h

variable {X : Finset V}
variable (a : Prices s (live E (cutPrice w t D)) (M ∩ live E (cutPrice w t D))
      (live A (dropAll p t)) (dropAll p t) (cutPrice w t D) r X d)
include a

omit h in
/-- Lift the previous deletion on precisely the currently requested old winners.
If none was requested, do not cut at this stage. -/
theorem prior (S : Finset V) (hne : S.Nonempty) :
    ∃ u ∈ S, ∃ R ⊆ E, ∀ B ⊆ A, Untouched s R S B →
      (∑ v ∈ S, d v) - d u + (∑ v ∈ B ∩ live A (dropAll p t), dropAll p t v)
        ≤ ∑ i ∈ R, cutPrice w t D i := by
  rw [sum_live (S:=S) (fun v _ => a.absent v)]
  by_cases hn : (S ∩ X).Nonempty
  · obtain ⟨u,hu,R,hr,_,hp⟩ := a.rebate _ inter_subset_right hn
    refine ⟨u,(mem_inter.mp hu).1,R,hr.trans (live_sub _ _),?_⟩
    intro B _ hb
    exact hp _ inter_subset_right ⟨hb.1.sub inter_subset_left,fun _ hx _ hy =>
      hb.2 _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1⟩
  · obtain ⟨u,hu⟩ := hne
    refine ⟨u,hu,∅,empty_subset _,?_⟩
    intro B _ hb
    have he : B = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun _ hx => hb.2 _ hx _ hu (by simp [Same])
    rw [not_nonempty_iff_eq_empty.mp hn,he]
    simp [a.pos]

theorem charge (ha : Apart s E Y) (hy : Y ⊆ A)
    (hs : S ⊆ Y) (hne : S.Nonempty) :
    ∃ u ∈ S, ∃ T ⊆ E, Apart s T S ∧
      ∀ B ⊆ A, Untouched s T S B →
        (∑ v ∈ S, award Y t d v) - award Y t d u + (∑ v ∈ B, p v) ≤ ∑ i ∈ T, w i := by
  obtain ⟨u,hu,R,hr,hp⟩ := prior a S hne
  obtain ⟨U,hr',hU,hUA,hUB⟩ := refine_cuts h.compatible hr (ha.sub hs)
  obtain ⟨T,ht⟩ := saturate h.compatible h.traces hU
  refine ⟨u,hu,T,ht.small,hUA.more ht.sub,?_⟩
  intro B hb hb'
  have hfirst := hp _ hb (hUB _ (ht.earlier (hs.trans hy) hb hb'))
  have hcard : (S.card:ℚ)+B.card ≤ ((T ∩ D).card:ℚ)+1 := by
    exact_mod_cast ht.both (hs.trans hy) hb hUA hb'
  have hstep := sum_le_sum_of_subset_of_nonneg hr' (fun i hi _ => h.we' _ (hU hi))
  rw [h.earlier hb,sum_award hs,award,ite_eq_left (hs hu)]
  linarith only [hfirst,hstep,ht.cost h.we',mul_le_mul_of_nonneg_right hcard h.time.le]

end Discount
end
end R67.Split
