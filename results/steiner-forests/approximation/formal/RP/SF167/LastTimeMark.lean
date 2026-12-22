import RP.SF167.Concurrent
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

namespace Tracks
open Clusters
variable {d' : D} {v v' z₀ : V} {w₀ : Finset V} {p₀ : Bool → V}


def longRows (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V) :=
  T.filter fun q => 2<count g P F q J

structure Interest (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (J J' : Finset V) (t : ℚ) (i : Mask D) : Prop where
  diff : J≠J'
  state : i ∈ g.labels P h
  big : 1 < g.x P h i
  whom : owners g P F i={J,J'}
  last : ∃ d, finalMask g P F T J d≠0
  keeps : ∀ d, finalMask g P F T J d≠0 → i d≠0
  meeting : ∃ q ∈ T,count g P F q J=2 ∧ 2<count g P F q J'
  double : ∃ r ∈ T,r.finish=t ∧ 2 ≤ (showing g r i).card

variable {L : Finset V}
variable (hc : ActualClock g P F h Y T)

theorem Interest.single (hh : g.Progress P g.cost h) (he : Interest g P F h T J J' t i)
    (hf : Interest g P F h T J L s j) : J'=L := by
  obtain ⟨d,hd⟩ := he.last
  have hi := Net.exclusive hh he.state hf.state he.big hf.big (he.keeps d hd) (hf.keeps d hd)
  have hj : J' ∈ owners g P F i := he.whom.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  rw [hi,hf.whom] at hj
  exact mem_singleton.mp ((mem_insert.mp hj).resolve_left (Ne.symm he.diff))

include hc

theorem later_start (hq : q ∈ T) (hm : count g P F q J=2) (hn : 2<count g P F q J') :
    (longRows g P F T J).card < (longRows g P F T J').card := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    have hl : z.finish ≤ q.finish := le_of_not_gt fun h0 =>
      he.not_ge ((count_mono (hc.nested hq hz h0.le).1).trans hm.le)
    exact mem_filter.mpr ⟨hz,hn.trans_le (count_mono (hc.nested hz hq hl).1)⟩
  exact fun hsub => (lt_irrefl 2)
    ((mem_filter.mp (hsub (mem_filter.mpr ⟨hq,hn⟩))).2.trans_eq hm)

theorem Interest.ordering (he : Interest g P F h T J J' t i) :
    t ≤ age g P F T J ∧ age g P F T J ≤ age g P F T J' ∧
    (longRows g P F T J).card < (longRows g P F T J').card := by
  obtain ⟨d,hd⟩ := he.last
  obtain ⟨r,hr,rfl,hb⟩ := he.double
  obtain ⟨q,hq,h₁,h₂⟩ := he.meeting
  obtain ⟨e,he',ht⟩ := owner_iff.mp
    (show J' ∈ owners g P F i from he.whom.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have h₃ := equal_length hc hr hb (he.keeps d hd) he'
  have h₄ := (last_iff.mp hd).2
  refine ⟨((wait_test hc hr).mp (double_row hb (he.keeps d hd)).1).trans_eq h₄,
    ?_,later_start hc hq h₁ h₂⟩
  rw [←h₄,h₃,age,during,sum_filter]
  apply sum_le_sum
  intro z _
  by_cases hw : waits g z e
  · rw [timeAt,ite_eq_left hw,ite_eq_left (occupied_iff.mpr ⟨e,ht,hw⟩)]
  rw [timeAt,ite_eq_right hw]
  split;exact z.pos.le;exact le_rfl

omit hc in
theorem Interest.starts (he : Interest g P F h T J J' t i) :
    ∃ r ∈ T,r.finish=t ∧
      (atMost g P F r J 2 → ∀ U ∈ traffic g P F r J,owners g P F (word g U)={J,J'}) := by
  obtain ⟨d,hd⟩ := he.last
  obtain ⟨r,hr,rfl,hb⟩ := he.double
  refine ⟨r,hr,rfl,?_⟩
  intro ha U hu
  have h₂ := le_antisymm ha.2 (occupied_two ha.1)
  have h₃ := (double_row hb (he.keeps _ hd))
  rw [← twin_rows h₂ (last_iff.mp hd).1 h₃.1,h₃.2] at hu
  rw [(mem_filter.mp hu).2,he.whom]

theorem Interest.stays (he : Interest g P F h T J J' t i)
    (hq : q ∈ T) (ht : t ≤ q.finish) (ha : atMost g P F q J 2)
    (hu : U ∈ traffic g P F q J) : J' ∈ owners g P F (word g U) := by
  obtain ⟨d,hd⟩ := he.last
  obtain ⟨r,hr,rfl,hb⟩ := he.double
  obtain ⟨e,he',hj⟩ := owner_iff.mp
    (show J' ∈ owners g P F i from he.whom.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have h₁ := le_antisymm ha.2 (occupied_two ha.1)
  have h₂ := (wait_test hc hq).mpr ((owner_age hc hq ha.1).trans_eq (last_iff.mp hd).2.symm)
  rw [←twin_rows h₁ (last_iff.mp hd).1 h₂] at hu
  have h₃ := same_sites hb (he.keeps _ hd) he' (hc.nested hr hq ht).1 hu
  have h₄ := still_waits hc hr hq hb (he.keeps _ hd) he' h₂
  exact owner_iff.mpr ⟨e,(at_site h₄ h₃).2,hj⟩
end Tracks
end Season
end Era
end
end R67
