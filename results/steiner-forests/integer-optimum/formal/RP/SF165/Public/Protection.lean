import RP.SF165.Public.Dominance
import RP.SF167.LaterSolo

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

/-- The first private two-seat interval is counted as protected. Equal
clock values never create an extra interval. -/
def alone (g : Net V E D) (P F : Finset E) (U : Finset V) (q : Era V E) :=
  Era.privateTime g P F q U ∧ Era.count g P F q U = 2

def bare (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (U : Finset V) (r : Era V E) :=
  live U 2 r ∧ ∀ q ∈ T, q.finish ≤ r.finish → ¬alone g P F U q

def clipped (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (U : Finset V) := height T (bare g P F T U)

variable {b : Crown V}
namespace Scene
variable (c : Scene g P F h S p ρ Y T K)
include c

theorem bare_lower (U : Finset V) : Lower T (bare g P F T U) := by
  intro r hr q hq he hu
  exact ⟨c.initial_live U 2 _ hr _ hq he hu.1,
    fun z hz h => hu.2 z hz (h.trans he)⟩

theorem first_private (hb : Hold S p (rank g ρ) U b)
    (ht : clipped g P F T U < b.b p U) :
    ∃ q ∈ T, alone g P F U q ∧ clipped g P F T U = 2*q.start ∧ live U 2 q := by
  rw [c.b_eq hb] at ht
  have hx : ∃ r ∈ T, live U 2 r ∧ ¬ bare g P F T U r := by
    by_contra! he
    exact ht.not_ge (incl he)
  obtain ⟨r,hr,hv,hn⟩ := hx
  have hy : ∃ q ∈ T, q.finish ≤ r.finish ∧ alone g P F U q := by
    by_contra! he
    exact hn ⟨hv,he⟩
  obtain ⟨q,hq,hqr,hq'⟩ := hy
  let A := T.filter (alone g P F U)
  obtain ⟨z,hz,hm⟩ := exists_min_image A Era.finish ⟨_,mem_filter.mpr ⟨hq,hq'⟩⟩
  have he := hm _ (mem_filter.mpr ⟨hq,hq'⟩)
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  have h₂ := c.initial_live U 2 _ hr _ hz (he.trans hqr) hv
  refine ⟨z,hz,hz',?_,h₂⟩
  unfold clipped
  rw [← upto_start c.clock hz]
  apply same
  intro e he
  constructor
  · exact fun h => lt_of_not_ge fun le => h.2 _ hz le hz'
  · intro h
    exact ⟨c.initial_live U 2 _ hz _ he h.le h₂,
      fun _ ht hle ha => h.not_ge ((hm _ (mem_filter.mpr ⟨ht,ha⟩)).trans hle)⟩

theorem inactive_third (hu : U ∈ g.parts (P ∪ F))
    (hb : Hold S p (rank g ρ) U b) (ht : clipped g P F T U < b.b p U) :
    b.c p U ≤ clipped g P F T U := by
  obtain ⟨r,hr,ha,he,_⟩ := c.first_private hb ht
  rw [he]
  exact le_of_not_gt fun h => by
    have hh := (c.third_live hr hb).mpr h
    have hu := (c.owned_count hr hu).trans_eq ha.2
    omega

theorem isolated (hu : U ∈ g.parts (P ∪ F)) (hw : W ∈ g.parts (P ∪ F))
    (hne : U ≠ W) (hb : Hold S p (rank g ρ) U b)
    (ht : clipped g P F T U < b.b p U)
    (hw' : clipped g P F T U < peak p W) :
    ¬ Stop.met g P F h K U W (clipped g P F T U) := by
  obtain ⟨r,hr,ha,he,_⟩ := c.first_private hb ht
  intro hm
  have hl : clipped g P F T U ≤ 2*r.finish := by rw [he]; linarith [r.positive]
  have hC := c.same_after hr hu hw hl hm
  have hc := (c.top_live hr).mpr (he ▸ hw')
  have hp : 0 < Era.count g P F r W := hc.trans (c.owned_count hr hw)
  exact hne ((Era.private_iff.mp ha.1).2 W hp hC.symm).symm

end Scene
end
end R65.Public
