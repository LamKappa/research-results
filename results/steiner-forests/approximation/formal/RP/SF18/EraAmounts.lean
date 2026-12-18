import RP.SF18.Markers
namespace RSF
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


def showing (g : Net V E D) (r : Era V E) (σ : Mask D) :=
  (g.active r.old).filter (fun U => word g U = σ)
def events (g : Net V E D) (r : Era V E) (σ : Mask D) : ℚ :=
  ((showing g r σ).card:ℚ)

def timeAt (g : Net V E D) (r : Era V E) (d : D) : ℚ :=
  if waits g r d then r.len else 0
def during (g : Net V E D) (T : Finset (Era V E)) (d : D) :=
  ∑ r ∈ T, timeAt g r d

omit [Fintype D] [Fintype V] [DecidableEq V] in
theorem timeAt_nn (g : Net V E D) (r : Era V E) (d : D) :
    0 ≤ timeAt g r d := by unfold timeAt; split; exact r.pos.le; exact le_rfl

theorem showing_sub (g : Net V E D) (r : Era V E) (hd : σ d ≠ 0) :
    showing g r σ ⊆ positions g r d := by
  intro W hw
  obtain ⟨h1,h2⟩ := mem_filter.mp hw
  exact ((on_row h1).mp (show word g W d ≠ 0 by rwa [h2])).2

theorem vanished (g : Net V E D) (r : Era V E) (hd : σ d ≠ 0) (hn : ¬waits g r d) :
    showing g r σ = ∅ := by
  apply eq_empty_of_forall_notMem
  intro W hw
  obtain ⟨h1,h2⟩ := mem_filter.mp hw
  exact hn ((on_row h1).mp (show word g W d ≠ 0 by rwa [h2])).1

theorem at_most (g : Net V E D) (r : Era V E) (hd : σ d ≠ 0) : events g r σ ≤ 2 := by
  have hc : (showing g r σ).card ≤ 2 := by
    by_cases h : waits g r d
    · exact (card_le_card (showing_sub g r hd)).trans_eq (two_positions h)
    rw [vanished g r hd h]
    simp
  unfold events
  exact_mod_cast hc

theorem here (hr : Sound g r) (hd : σ d ≠ 0) :
    copies g r (place g r d) σ = showing g r σ := by
  ext U
  simp only [copies,localRows,showing,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,
    fun h => ⟨⟨h.1,holder_eq hr h.1 (by rwa [h.2])⟩,h.2⟩⟩

include hc
omit [Fintype D] in
theorem recorded (hr : r ∈ T) (hu : U ∈ g.active r.old) :
    r.stamp U ∈ g.records h P 0 := by
  let f := fun z : Stamp V => if z = r.stamp U then (1:ℚ) else 0
  have hn (z : Stamp V) : 0 ≤ f z := by unfold f; split <;> norm_num
  by_contra h0
  have hz : ((g.records h P 0).map f).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact ite_eq_right (fun (hh : z = r.stamp U) => h0 (hh ▸ hz))
  have ht : 0 < ∑ z ∈ T, revenues g z f := by
    apply sum_pos' (fun _ _ => sum_nonneg (fun _ _ => hn _))
    exact ⟨r,hr,sum_pos' (fun _ _ => hn _) ⟨U,hu,by simp [f]⟩⟩
  rw [← hc.account,hz] at ht
  exact (lt_irrefl _) ht

omit [Fintype D] in
theorem in_dates (hr : r ∈ T) (hu : U ∈ g.active r.old) : r.finish ∈ g.dates P h :=
  mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,recorded hc hr hu,rfl⟩))

theorem use_time (σ : Mask D) :
    g.publicTime P h σ = ∑ r ∈ T, events g r σ * r.len := by
  let f := fun z : Stamp V => if g.sig z.cut = σ then z.len else 0
  let l := g.records h P 0
  have h1 : g.publicTime P h σ = ∑ i, f (l.get i) := by
    simp only [Net.publicTime,Net.exposure,fiber,Net.word,← sum_filter,f,l]
    rfl
  rw [h1,Net.sum_get,hc.account]
  apply sum_congr rfl
  intro r _
  unfold revenues events showing
  simp only [f,stamp,word,← sum_filter,sum_const,nsmul_eq_mul]
  rfl

omit [Fintype D] in
theorem use_name (hh : g.Progress P g.cost h) (d : D) :
    g.untilJoined h P (g.ask d).1 (g.ask d).2 = during g T d := by
  have he := Net.named_time hh 0 d
  rw [hc.account] at he
  have hc' (r : Era V E) (_ : r ∈ T) : revenues g r (g.crossesFor d) = 2*timeAt g r d := by
    change (∑ U ∈ g.active r.old, if g.sig (Net.tag U) d ≠ 0 then r.len else 0) = _
    rw [← sum_filter,Net.named_blocks]
    unfold timeAt waits
    split
    next => simp
    next hz => rw [sum_pair (mt g.block_eq.mp hz)];simp [two_mul]
  rw [sum_congr rfl hc',← mul_sum] at he
  unfold during
  linarith only [he]

end Era
end
end RSF

