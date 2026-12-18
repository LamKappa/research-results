import RP.SF85.ZoneRank
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}
variable {l : Shift} {m : Finset V → ℕ}

variable {Q : Finset (Finset V)} {D₀ : Finset D} {S₀ : Finset (Mask D)}

def capRank := limit * threshold rounds

def dictionary (g : Net V E D) (P : Finset E) (h : History E) :=
  univ.filter (fun σ => 0 < g.publicTime P h σ)

def close (g : Net V E D) (P : Finset E) (h : History E) (S₀ : Finset (Mask D)) :=
  (dictionary g P h).filter fun σ => σ ∈ rows id S₀

structure Base (g : Net V E D) (P : Finset E) (h : History E) (S₀ : Finset (Mask D))
    (D₀ : Finset D) : Prop where
  visible : S₀ ⊆ dictionary g P h
  generators : S₀.card ≤ capRank
  coordinates : D₀.card ≤ capRank
  resolved : Port.Resolves D₀ (close g P h S₀)

theorem in_wordbook {z : Stamp V} (hz : z ∈ g.records h P 0) :
    g.sig z.cut ∈ dictionary g P h := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  unfold Net.publicTime Net.exposure
  apply sum_pos (fun i _ => (Stamp.pos _))
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,show g.word (g.records h P 0).get i = _ by
    unfold Net.word; rw [hi]⟩⟩

theorem nonzero_key (hh : g.Progress P g.cost h) (hi : σ ∈ dictionary g P h) :
    σ ≠ 0 := by
  have he := (mem_filter.mp hi).2
  obtain ⟨i,hm⟩ : (fiber univ (g.word (g.records h P 0).get) σ).Nonempty := by
    by_contra hn
    unfold Net.publicTime Net.exposure at he
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at he
    exact lt_irrefl _ he
  rw [← (mem_filter.mp hm).2]
  exact (g.ledger_funded hh).active _ (mem_univ _)

theorem closed_span (g : Net V E D) (P : Finset E) (h : History E)
    (S₀ : Finset (Mask D)) :
    rows id (close g P h S₀) ≤ rows id S₀ :=
  rows_le.mpr (fun _ h => (mem_filter.mp h).2)

include hc
theorem seen_all (Q : Finset (Finset V)) (m : Finset V → ℕ) :
    reached g P F T m Q ⊆ dictionary g P h := by
  intro σ hσ
  obtain ⟨_,r,hr,U,hu,rfl,_⟩ := mem_filter.mp hσ
  exact in_wordbook (recorded hc hr hu)

end Era
end
end R85

