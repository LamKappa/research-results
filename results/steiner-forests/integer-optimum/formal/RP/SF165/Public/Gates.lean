import RP.SF165.Stop.Interface
import RP.SF167.RecordClock
import RP.SF167.TrialScale
namespace R65.Public
noncomputable section
open R67 R67.Net Finset QCode
open scoped Classical
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  {g : Net V E D} {P Q I F : Finset E} {h : History E} {s t : ℚ}
  {w : E → ℚ} {x y z : V} {d e f : D} {S U B : Finset V} {i : E}
  {ρ : D → ℕ} {p : V → ℚ}
variable {T : Finset (Era V E)} {r q : Era V E} {Y : ℚ}
    {Z L K : Finset (TrialID V E)} {a : TrialID V E} {W J : Finset V}

/-- By the beginning of an open interval, all comparisons whose
posted price is strictly less than twice its end have entered. -/
def Timed (g : Net V E D) (P : Finset E) (h : History E) (s : ℚ)
    (K : Finset (TrialID V E)) (q : Era V E) :=
  ∀ a ∈ K, g.virtualFee h P a + 2*s < 2*q.finish → a ∈ q.cmp

theorem timed_later (hh : g.Groups (insert i P) h B p (Z ∪ L) K Y)
    (ht : Timed g (insert i P) h (s+t) K q) (hs : Z ∪ L ⊆ q.cmp) :
    Timed g P (.tick i t h) s (L ∪ K) q := by
  intro a ha he
  rcases mem_union.mp ha with hL|hK
  · exact hs (mem_union_right _ hL)
  have hd := g.group_dates hh a hK
  have hn := mt (fun hw => g.lift_walk hw (subset_insert i P)) hd.2.2.2.1
  rw [g.fee_step hd.1 hn] at he
  exact ht a hK (by linarith)

theorem timed_now (hu : L ⊆ g.links P (insert i P) S)
    (hh : g.Groups (insert i P) h B p (Z ∪ L) K Y)
    (q : Era V E) (hq : q.finish = s + t) :
    Timed g P (.tick i t h) s (L ∪ K) q := by
  intro a ha he
  rw [hq] at he
  rcases mem_union.mp ha with hL|hK
  · obtain ⟨hc,_,_,hne,hw⟩ := (mem_filter.mp (hu hL)).2
    rw [g.fee_step hc hne,g.fee_past hw] at he
    linarith
  · have hd := g.group_dates hh a hK
    have hn := mt (fun hw => g.lift_walk hw (subset_insert i P)) hd.2.2.2.1
    rw [g.fee_step hd.1 hn] at he
    linarith [g.ghost_nn (g.group_roster hh) a]

end
end R65.Public
