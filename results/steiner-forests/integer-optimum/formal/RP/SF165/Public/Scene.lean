import RP.SF165.Public.Agenda
import RP.SF165.Public.Opening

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

/-- A schedule carries the exact owners for one arbitrary comparison;
the publicly computed name weights are kept fixed. -/
structure Scene (g : Net V E D) (P F : Finset E) (h : History E)
    (S : Finset V) (p : V → ℚ) (ρ : D → ℕ) (Y : ℚ)
    (T : Finset (Era V E)) (K : Finset (TrialID V E)) : Prop where
  served : g.completes P F
  timeline : g.Groups P h S p (realIds V (P ∪ F)) K Y
  clock : ActualClock g P F h Y T
  first : S = elected g ρ P
  start : Stable g ρ P
  positive : ∀ v, v ∈ S ↔ 0 < p v
  order : ∀ r ∈ T, Stable g ρ r.old ∧ r.names = elected g ρ r.old
  stamp : ∀ r ∈ T, Timed g P h 0 K r
  total : ∀ v, p v = height T (fun r => v ∈ r.names)

theorem setup [Fintype E] [QCode D] (ha : g.Progress P g.cost h) (hz : g.free ⊆ P)
    (hf : g.completes P F) :
    let l := report h P 0
    let R := rating g l
    ∃ Y T K, Scene g P F h (elected g R P) (gift g R l) R Y T K := by
  let l := report h P 0
  let R := rating g l
  have hh : ∀ a ∈ l, Stable g R a.1 := by
    rintro ⟨Q,i,t,s⟩ hm
    exact stable hm
  have hs : Stable g R P := by
    unfold R l
    cases ha with
    | done he =>
      exact ⟨rating_inj ..,fun {_ _} _ hd => (hd (he _)).elim⟩
    | @tick _ _ i t k _ _ _ _ _ _ =>
      exact stable (i:=i) (t:=0) (u:=t) (by rw [report];exact List.mem_cons_self)
  obtain ⟨h1,h2⟩ := g.comparison_start hf
  obtain ⟨K,Y,T,ht,hc⟩ := agenda ha hh h1 h2
  refine ⟨Y,T,K,hf,ht,hc.clock,rfl,hs,?_,hc.order,hc.stamp,hc.total⟩
  intro v
  refine ⟨initial_positive ha hz hh,?_⟩
  intro hv
  by_contra hn
  exact (ne_of_gt hv) ((g.prize_balance (g.group_roster ht)).2.1 _ hn)

namespace Scene
variable (c : Scene g P F h S p ρ Y T K)
include c

theorem nn (v : V) : 0 ≤ p v := (g.prize_balance (g.group_roster c.timeline)).1 _

theorem old (hr : r ∈ T) : r.names ⊆ S := by
  rw [(c.order r hr).2,c.first]
  exact downstream (c.clock.origin _ hr).2.1

theorem earlier (hr : r ∈ T) (hq : q ∈ T) (he : q.finish ≤ r.finish) :
    r.names ⊆ q.names := by
  rw [(c.order r hr).2,(c.order q hq).2]
  exact downstream (c.clock.nested hq hr he).1

theorem held (v : V) : Lower T (fun r => v ∈ r.names) :=
  fun _ hr _ hq he hv => c.earlier hr hq he hv

theorem met_le (hr : r ∈ T) (ht : t ≤ 2*r.finish)
    (hm : Stop.met g P F h K U W t) :
    ∃ v ∈ U, ∃ w ∈ W, g.overlay.walk r.cmp v w := by
  obtain ⟨v,hv,w,hw,hvw⟩ := hm
  refine ⟨v,hv,w,hw,g.overlay.lift_walk hvw ?_⟩
  intro j hj
  rcases mem_union.mp hj with hJ|hJ
  · exact (c.clock.origin _ hr).2.2 hJ
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hJ
  exact c.stamp _ hr _ h₁ (by linarith)

end Scene
end
end R65.Public
