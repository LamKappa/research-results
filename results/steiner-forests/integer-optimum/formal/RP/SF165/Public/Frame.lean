import RP.SF165.Public.Pack
import RP.SF165.Public.BitSeats
import RP.SF165.Core.Runtime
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

variable [Fintype E] [QCode D]

abbrev lastName (g : Net V E D) (P : Finset E) (h : History E) := rating g (report h P 0)
abbrev seats (g : Net V E D) (P : Finset E) (h : History E) := elected g (lastName g P h) P
abbrev award (g : Net V E D) (P : Finset E) (h : History E) :=
  gift g (lastName g P h) (report h P 0)
abbrev priorityKey (g : Net V E D) (P : Finset E) (h : History E) :=
  rank g (lastName g P h)

omit [Fintype E] in
theorem active (ha : g.Progress P g.cost h) :
    Priority g (seats g P h) (priorityKey g P h) P h (seats g P h) (award g P h) :=
  priority ha _

omit [Fintype V] [DecidableEq V] [QCode D] [Fintype D] [Fintype E] in
theorem nonempty (hn : ¬g.serves P) : Nonempty D ∧ Nonempty V := by
  unfold Net.serves at hn
  push Not at hn
  obtain ⟨d,_⟩ := hn
  exact ⟨⟨d⟩,⟨(g.ask d).1⟩⟩

theorem starts (ha : g.Progress P g.cost h) (hz : g.free ⊆ P) (hn : ¬g.serves P) :
    0 < g.volume h P := by
  unfold Net.serves at hn
  push Not at hn
  obtain ⟨d,hd⟩ := hn
  have hr := (active ha).roster
  obtain ⟨v,hv,_⟩ := (g.first_leaders hr).full _ (incident (Or.inl rfl) (d:=d) hd)
  have hs : ∀ a ∈ report h P 0, Stable g (lastName g P h) a.1 := by
    rintro ⟨Q,i,t,s⟩ hm
    exact stable hm
  have hp : 0 < award g P h v := initial_positive ha hz hs hv
  obtain ⟨h₁,_,h₂⟩ := g.prize_balance hr
  linarith only [h₂,hp,single_le_sum (f:=award g P h) (fun i _ => h₁ i) (mem_univ v)]

theorem compare_all [Nonempty V] (ha : g.Progress P g.cost h) (hz : g.free ⊆ P)
    (hf : g.completes P F) :
    ∃ Y T K b,
      Scene g P F h (seats g P h) (award g P h) (lastName g P h) Y T K ∧
      Allocation g P F (seats g P h) (award g P h) (lastName g P h) T b ∧
      Interface g P F h (seats g P h) (award g P h) (priorityKey g P h)
        (Meter.read g P F T (lastName g P h) b) K b := by
  obtain ⟨Y,T,K,c⟩ := setup ha hz hf
  obtain ⟨b,u⟩ := c.allocation
  exact ⟨Y,T,K,b,c,u,c.bridge u⟩

end
end R65.Public
