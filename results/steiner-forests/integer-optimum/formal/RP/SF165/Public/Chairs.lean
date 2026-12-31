import RP.SF165.Public.Principal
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
namespace Scene
variable (c : Scene g P F h S p ρ Y T K)
include c


theorem compare (hr : r ∈ T) :
    ((g.parts (P ∪ F)).filter (fun U => Leads g P F ρ U r)).card =
      g.overlay.spread r.cmp r.names := by
  let A := (g.parts (P ∪ F)).filter fun U => Leads g P F ρ U r
  have he : A.image (Era.chamber g r) = Era.clusters g r := by
    ext C
    constructor
    · intro hC
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hC
      obtain ⟨d,rfl,hd⟩ := (mem_filter.mp hU).2
      rw [Era.chamber_group c.clock hr]
      exact Era.in_cluster (c.clock.sound _ hr) hd.1
    · intro hC
      obtain ⟨d,rfl,hd⟩ := c.winner hr hC
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨g.mem_parts _ (g.ask d).1,d,rfl,hd⟩,
        Era.chamber_group c.clock hr d⟩
  have hi : Set.InjOn (Era.chamber g r) (↑A : Set (Finset V)) := by
    intro U hU W hW he'
    obtain ⟨d,rfl,hd⟩ := (mem_filter.mp (show U ∈ A from hU)).2
    obtain ⟨e,rfl,he'₁⟩ := (mem_filter.mp (show W ∈ A from hW)).2
    rw [Era.chamber_group c.clock hr,Era.chamber_group c.clock hr] at he'
    exact congrArg (g.target P F) (c.only hr hd he'₁ he')
  change A.card = (Era.clusters g r).card
  rw [← he,card_image_of_injOn hi]

theorem integrate :
    ∑ U ∈ g.parts (P ∪ F), height T (Leads g P F ρ U) = Y := by
  simp only [layers]
  rw [sum_comm,← c.clock.bill]
  apply sum_congr rfl
  intro r hr
  have he : (∑ U ∈ g.parts (P ∪ F), if Leads g P F ρ U r then 2*r.len else 0)
      = ∑ _U ∈ (g.parts (P ∪ F)).filter (fun U => Leads g P F ρ U r), 2*r.len := by
    rw [sum_filter]
  rw [he,sum_const,c.compare hr,nsmul_eq_mul,mul_comm]
  rfl

end Scene
end
end R65.Public
