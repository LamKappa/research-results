import RP.SF165.Public.Gates
import RP.SF165.Public.Elected
import RP.SF165.Public.Layer
import RP.SF167.EraLinks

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

/-- The very same list of positive intervals is used for admission fees
and the stopping comparison. Past virtual edges are retained. -/
structure Agenda (g : Net V E D) (P : Finset E) (Z : Finset (TrialID V E))
    (h : History E) (s : ℚ) (Y : ℚ) (K : Finset (TrialID V E))
    (ρ : D → ℕ) (T : Finset (Era V E)) : Prop where
  clock : R67.Clock g P Z h s Y T
  order : ∀ r ∈ T, Stable g ρ r.old ∧ r.names = elected g ρ r.old
  stamp : ∀ r ∈ T, Timed g P h s K r
  total : ∀ v, gift g ρ (report h P s) v = height T (fun r => v ∈ r.names)

theorem agenda (ha : g.Progress P w h) (hs : ∀ a ∈ report h P s, Stable g ρ a.1)
    (hz : g.overlay.serves Z) (hp : g.protects P Z) :
    ∃ K Y T, g.Groups P h (elected g ρ P) (gift g ρ (report h P s)) Z K Y ∧
      Agenda g P Z h s Y K ρ T := by
  induction ha generalizing s Z with
  | done hc =>
    refine ⟨∅,0,∅,?_,R67.Clock.nil ..,?_,?_,?_⟩
    · rw [vacant ρ hc]
      exact .done hc hz
    · simp
    · simp
    · intro v
      simp [gift,report,height]
  | @tick P w i t h _ _ ht _ _ _ ih =>
    rw [report] at hs
    have he : Stable g ρ P := hs _ List.mem_cons_self
    let S := elected g ρ P
    have hnow : g.Leaders P S := leaders he
    have sub : elected g ρ (insert i P) ⊆ S := downstream (subset_insert i P)
    have h1 (j) (hj : j ∈ g.links P (insert i P) S) :
        (g.overlay.ends j).1 ∈ S ∧ (g.overlay.ends j).2 ∈ S :=
      ⟨(mem_filter.mp hj).2.2.1,(mem_filter.mp hj).2.2.2.1⟩
    obtain ⟨L,hL,hw,hc⟩ := g.overlay.supplement Z h1
    obtain ⟨K,Y,T,hf,hT⟩ := ih (s:=s+t) (fun a ha => hs a (List.mem_cons_of_mem _ ha))
      (g.overlay.lift_serves hz (show Z ⊆ Z ∪ L from subset_union_left))
      (g.protect_next hnow (subset_insert i P) hp hw)
    have hq (q) (hq : q ∈ T) : Timed g P (.tick i t h) s (L ∪ K) q :=
      timed_later hf (hT.stamp _ hq) (hT.clock.origin _ hq).2.2
    have hstep : g.Groups P (.tick i t h) S (gift g ρ (report (.tick i t h) P s))
        Z (L ∪ K) (2*t*(g.overlay.spread Z S:ℚ)+Y) := by
      rw [gift_tick]
      exact .step ht hnow sub hz hp hL hc hf
    rcases ht.eq_or_lt with eq|pos
    · subst t
      refine ⟨_,_,T,hstep,?_,hT.order,hq,?_⟩
      · rw [mul_zero,zero_mul,zero_add]
        exact R67.Clock.zero hT.clock
      · intro v
        rw [gift_tick,payNow,hT.total]
        simp
    · let r : Era V E := ⟨P,Z,S,s,t,pos⟩
      have hn : r ∉ T := fun hr => (not_le_of_gt r.positive) (hT.clock.origin _ hr).1
      refine ⟨_,_,insert r T,hstep,R67.Clock.push (r:=r) ⟨hnow,hz,hp⟩ hT.clock,?_,?_,?_⟩
      · intro q h
        rcases mem_insert.mp h with rfl|h
        · exact ⟨he,rfl⟩
        exact hT.order _ h
      · intro q h
        rcases mem_insert.mp h with rfl|h
        · exact timed_now hL hf _ rfl
        exact hq _ h
      · intro v
        rw [gift_tick,payNow,hT.total,height_step hn]
        by_cases hv : v ∈ elected g ρ P <;> simp [r,S,hv]

end
end R65.Public
