import RP.Pool.Pay
import RP.SF85.Weights
namespace Rates
open Finset R85
namespace NamedPool
variable {V E D : Type} [Fintype D] [Fintype V] [DecidableEq V] [DecidableEq E]
  {g : Net V E D} {P : Finset E} {h : History E}
  {i j : Mask D} {d : D}
  {A B S : Finset (Mask D)} {s : Mask D → ℚ}
  {L : Mask D → Finset D}


/-- The material relation counts a label once even if several of this
offer's named demands meet that label. -/
def sheet (g : Net V E D) (P : Finset E) (h : History E)
    (A : Finset (Mask D)) (L : Mask D → Finset D) (s : Mask D → ℚ) :
    Pool (Mask D) :=
  ⟨g.labels P h,A,fun i j => decide (∃ d ∈ L i,j d ≠ 0),
    g.publicTime P h,g.x P h,s⟩

theorem touches :
    j ∈ (sheet g P h A L s).touched i ↔
     j ∈ g.labels P h ∧ j ≠ i ∧ ∃ d ∈ L i,j d ≠ 0 := by
  simp only [Pool.touched,sheet,mem_filter,decide_eq_true_eq]

variable (hh : g.Progress P g.cost h)
include hh

theorem ready (ha : A ⊆ g.labels P h) (hs : ∀ i ∈ g.labels P h,0 ≤ s i ∧ s i ≤ J) :
    (sheet g P h A L s).Sound :=
  ⟨ha,fun _ hi => Net.exposure_iff.mpr hi,fun _ hi => Net.range_x hh hi,hs⟩

theorem other_mentions (hi : i ∈ g.labels P h) (hd : i d ≠ 0) :
    (∑ j ∈ (g.mentions P h d).erase i,g.publicTime P h j) ≤
      (2/g.x P h i-1)*g.publicTime P h i := by
  have hm : i ∈ g.mentions P h d := mem_filter.mpr ⟨hi,hd⟩
  have hx := Net.all_visits hh d
  rw [← add_sum_erase _ _ hm] at hx
  have hu := Net.endpoint_pos hh hi
  have hv := Net.exposure_iff.mpr hi
  have heq : 2/g.x P h i*g.publicTime P h i=2*g.lastVisit P h i := by
    rw [Net.x]
    field_simp
  have hb : g.death P h d ≤ g.lastVisit P h i := Net.after_user hd
  rw [sub_mul,heq,one_mul]
  linarith only [hx,hb]

theorem reserve_all (hi : i ∈ g.labels P h) (hd : i d ≠ 0)
    (hm : 0 < money (s i) (g.x P h i)) :
    money (s i) (g.x P h i)*g.publicTime P h i +
    (∑ j ∈ (g.mentions P h d).erase i,p*g.publicTime P h j)
       ≤ s i*g.publicTime P h i := by
  have h₀ := (Net.range_x hh hi).1
  have ht := other_mentions hh hi hd
  unfold money at hm ⊢
  split at hm
  next hx =>
    rw [ite_eq_left hx]
    have he : 2/g.x P h i-1 ≤ 1 := by
      rw [sub_le_iff_le_add,div_le_iff₀ h₀]
      linarith only [hx]
    have h1 := (lt_max_iff.mp hm).resolve_left (lt_irrefl _)
    rw [max_eq_right h1.le,decay,min_eq_right he,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left ht ppos.le]
  exact (lt_irrefl _ hm).elim

theorem applicable (hs : ∀ i ∈ g.labels P h,0 ≤ s i ∧ s i ≤ J)
    (ha : A ⊆ g.labels P h) (hi : i ∈ g.labels P h)
    (hl : 0 < ((sheet g P h A L s).answer i).l) (hd : i d ≠ 0) :
    i ∈ A ∧ 1 < g.x P h i ∧
    (∀ j ∈ (g.mentions P h d).erase i,g.x P h j ≤ 1) ∧
    (sheet g P h A L s).minimum i*g.publicTime P h i +
     (∑ j ∈ (g.mentions P h d).erase i,p*g.publicTime P h j)
       ≤ s i*g.publicTime P h i := by
  obtain ⟨ha',hx,hm⟩ := (ready (L:=L) hh ha hs).first_only hi hl
  refine ⟨ha',hx,?_,reserve_all hh hi hd hm⟩
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  exact le_of_not_gt fun h' => hne (Net.exclusive hh hj hi h' hx hj' hd)
end NamedPool
end Rates
