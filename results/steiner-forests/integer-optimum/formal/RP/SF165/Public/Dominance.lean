import RP.SF165.Public.Principal
import RP.SF165.Public.Width
import RP.SF167.Cohort

namespace R65.Public
noncomputable section
open R67 R67.Net Finset QCode Tempo.Sweep
open scoped Classical
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  {g : Net V E D} {P Q I F : Finset E} {h : History E} {s t : ℚ}
  {w : E → ℚ} {x y z : V} {d e f : D} {S U B : Finset V} {i : E}
  {l : List (Line E)} {ρ : D → ℕ} {p : V → ℚ}
variable {T : Finset (Era V E)} {r q : Era V E} {Y : ℚ}
    {Z L K : Finset (TrialID V E)} {a : TrialID V E} {W J : Finset V}

variable [Fintype D]
open Stop
variable {b : Crown V}
namespace Scene
variable (c : Scene g P F h S p ρ Y T K)
include c

theorem leading (hr : r ∈ T) (hl : Leads g P F ρ U r) (hb : Hold S p (rank g ρ) U b) :
    live U 2 r ∧ hasU b r := by
  obtain ⟨d,rfl,hd⟩ := hl
  obtain ⟨y,hy,h₁,h₂⟩ := c.both hr hd b.v
  have hm := c.rank_top hr hd h₂ hb.head.1
  have hh := hb.maximal _ hy (c.old hr h₁) hm
  refine ⟨(c.next_live hr hb).mpr ?_,(c.present hr).mpr (((c.present hr).mp h₁).trans_le hh)⟩
  exact ((c.present hr).mp h₁).trans_le (le_peak p hy)

theorem chamber_eq (hr : r ∈ T) (hU : U ∈ g.parts (P ∪ F)) (hx : x ∈ U) :
    Era.chamber g r U = g.overlay.block r.cmp x := by
  ext y
  constructor
  · intro hy
    obtain ⟨z,hz,hzy⟩ := mem_biUnion.mp hy
    have h := g.overlay.lift_walk (g.real_walk.mpr (g.same_part hU hz hx))
      (c.clock.origin _ hr).2.2
    exact g.overlay.in_block.mpr (g.overlay.walk_trans (g.overlay.in_block.mp hzy) h)
  · exact fun hy => mem_biUnion.mpr ⟨x,hx,hy⟩

theorem same_after (hr : r ∈ T) (hU : U ∈ g.parts (P ∪ F)) (hW : W ∈ g.parts (P ∪ F))
    (ht : t ≤ 2*r.finish) (hm : Stop.met g P F h K U W t) :
    Era.chamber g r U = Era.chamber g r W := by
  obtain ⟨x,hx,y,hy,hw⟩ := c.met_le hr ht hm
  rw [c.chamber_eq hr hU hx,c.chamber_eq hr hW hy]
  exact g.overlay.block_eq.mpr hw

theorem never (hU : U ∈ g.parts (P ∪ F)) (hW : W ∈ g.parts (P ∪ F))
    (hne : U ≠ W) (ht : t ≤ 0) : ¬Stop.met g P F h K U W t := by
  rintro ⟨x,hx,y,hy,hxy⟩
  have hn : Stop.before g P F h K t ⊆ realIds V (P ∪ F) := by
    intro j hj
    rcases mem_union.mp hj with he|he
    · exact he
    · exact ((g.ghost_nn (g.group_roster c.timeline) j).not_gt
        (lt_of_lt_of_le (mem_filter.mp he).2 ht)).elim
  have he := g.block_eq.mpr (g.real_walk.mp (g.overlay.lift_walk hxy hn))
  exact hne (((g.eq_of_in_part hU _).mp hx).trans (he.trans ((g.eq_of_in_part hW _).mp hy).symm))

theorem solitary_leader (hr : r ∈ T) (hu : Leads g P F ρ U r) (hw : Leads g P F ρ W r)
    (he : Era.chamber g r U = Era.chamber g r W) : U = W := by
  obtain ⟨d,rfl,hd⟩ := hu
  obtain ⟨e,rfl,he'⟩ := hw
  rw [Era.chamber_group c.clock hr,Era.chamber_group c.clock hr] at he
  exact congrArg (g.target P F) (c.only hr hd he' he)

theorem unique (hU : U ∈ g.parts (P ∪ F)) (hW : W ∈ g.parts (P ∪ F)) (hne : U ≠ W) :
    ¬Stop.met g P F h K U W (min (height T (Leads g P F ρ U)) (height T (Leads g P F ρ W))) := by
  let L := fun r => Leads g P F ρ U r ∧ Leads g P F ρ W r
  have hl : Lower T L := fun r hr q hq e hp =>
    ⟨c.lower_lead U r hr q hq e hp.1,c.lower_lead W r hr q hq e hp.2⟩
  rw [← inter (c.lower_lead U) (c.lower_lead W)]
  rcases le_or_gt (height T L) 0 with ht|ht
  · exact c.never hU hW hne ht
  obtain ⟨r,hr,hm,he⟩ := last_era c.clock hl ht
  exact fun h => hne (c.solitary_leader hr hm.1 hm.2 (c.same_after hr hU hW he.le h))

end Scene
end
end R65.Public
