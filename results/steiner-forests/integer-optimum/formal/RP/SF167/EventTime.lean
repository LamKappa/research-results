import RP.SF167.TrueRoads
import RP.SF167.Regular
namespace R67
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


theorem owner_nonempty (hu : U ∈ g.active r.old) :
    (owners g P F (word g U)).Nonempty := by
  obtain ⟨d,hd⟩ := user hu
  exact ⟨_,owner_iff.mpr ⟨d,hd,rfl⟩⟩

theorem last_paid (hh : g.Progress P g.cost h) (hσ : σ ∈ g.labels P h) :
    ∃ d, σ d ≠ 0 ∧ g.lastVisit P h σ = g.death P h d := by
  have hn := Net.activeD_nonempty hh hσ
  have h' := hn.image (g.death P h)
  unfold Net.lastVisit
  dsimp only
  rw [dite_eq_left h']
  obtain ⟨d,hd,he⟩ := mem_image.mp (max'_mem _ h')
  exact ⟨d,(mem_filter.mp hd).2,he.symm⟩

include hc

theorem age_test (hr : r ∈ T) :
    0 < count g P F r J ↔ r.finish ≤ age g P F T J := by
  refine ⟨owner_age hc hr,?_⟩
  intro hle
  by_contra hno
  have ht := hc.balance _ hr
  rw [zero_add] at ht
  let B := T.filter fun q => q.finish ≤ r.finish
  have h0 : r ∈ B := mem_filter.mpr ⟨hr,le_rfl⟩
  have hs : T.filter (fun q => 0 < count g P F q J) ⊆ B.erase r := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    have he : q.finish < r.finish := lt_of_not_ge (fun h =>
      hno (h2.trans_le (count_mono (hc.nested hr h1 h).1)))
    exact mem_erase.mpr ⟨by intro ha;rw [ha] at he;exact lt_irrefl _ he,mem_filter.mpr ⟨h1,he.le⟩⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f:=fun q => q.len) hs (fun i _ _ => i.pos.le)
  have h2 := add_sum_erase B (fun q => q.len) h0
  change (∑ q ∈ B,q.len)=_ at ht
  unfold age at hle
  linarith only [h1,h2,ht,hle,r.pos]

omit [Fintype D] in
theorem wait_test (hr : r ∈ T) : waits g r d ↔ r.finish ≤ during g T d := by
  let A := T.filter fun q => waits g q d
  have he : during g T d = ∑ q ∈ A,q.len := by
    unfold A during timeAt;rw [sum_filter]
  have ht := hc.balance _ hr
  rw [zero_add] at ht
  let B := T.filter fun q => q.finish ≤ r.finish
  rw [he,←ht]
  constructor
  · intro h
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨h1,h2⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨h1,prior_wait (hc.nested h1 hr h2).1 h⟩
    · exact fun i _ _ => i.pos.le
  intro hle
  by_contra hno
  have h0 : r ∈ B := mem_filter.mpr ⟨hr,le_rfl⟩
  have hs : A ⊆ B.erase r := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    have hx : q.finish < r.finish := lt_of_not_ge (fun h =>
      hno (prior_wait (hc.nested hr h1 h).1 h2))
    exact mem_erase.mpr ⟨by intro ha;rw [ha] at hx;exact lt_irrefl _ hx,mem_filter.mpr ⟨h1,hx.le⟩⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f:=fun q => q.len) hs (fun i _ _ => i.pos.le)
  have h2 := add_sum_erase B (fun q => q.len) h0
  change (∑ q ∈ B,q.len) ≤ _ at hle
  linarith only [h1,h2,hle,r.pos]

theorem last_active (hJ : ∃ r ∈ T, 0 < count g P F r J) :
    ∃ d, g.target P F d=J ∧ during g T d = age g P F T J ∧
        ∀ r ∈ T, 0 < count g P F r J → waits g r d := by
  let A := T.filter (fun q => 0 < count g P F q J)
  obtain ⟨r,hr,h1⟩ := hJ
  obtain ⟨q,hq,hmax⟩ := exists_max_image A finish ⟨r,mem_filter.mpr ⟨hr,h1⟩⟩
  obtain ⟨hq',h2⟩ := mem_filter.mp hq
  obtain ⟨d,hd,hw⟩ := occupied_iff.mp h2
  have eq (v : Era V E) (hv : v ∈ T) : waits g v d ↔ 0 < count g P F v J :=
    ⟨fun hx => occupied_iff.mpr ⟨d,hd,hx⟩,
      fun h => prior_wait (hc.nested hv hq' (hmax v (mem_filter.mpr ⟨hv,h⟩))).1 hw⟩
  refine ⟨d,hd,?_,fun v hv => (eq v hv).mpr⟩
  rw [during,age,sum_filter]
  exact sum_congr rfl fun v hv => by rw [timeAt,eq v hv]; split_ifs <;> rfl

theorem post_owner (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hj : J ∈ owners g P F (word g U)) :
    0 < count g P F r J ∧ chamber g r J=holder g r U :=
  owner_group hc hr (mem_filter.mpr ⟨hu,rfl⟩) hj

theorem appears_public (hr : r ∈ T) (hu : U ∈ g.active r.old) :
    word g U ∈ g.labels P h := by
  have he := in_wordbook (recorded hc hr hu)
  exact Net.exposure_iff.mp (mem_filter.mp he).2

theorem late_bound (hh : g.Progress P g.cost h) (hr : r ∈ T)
    (hu : U ∈ g.active r.old) : r.finish ≤ g.lastVisit P h (word g U) := by
  obtain ⟨d,hd⟩ := user hu
  have hx := (wait_test hc hr).mp ((on_row hu).mp hd).1
  rw [← use_name hc hh] at hx
  exact hx.trans (Net.after_user hd)

omit hc in
theorem max_life (hh : g.Progress P g.cost h) (hσ : σ ∈ g.labels P h)
    (h₀ : ActualClock g P F h Y T) (h1 : ∀ d, σ d ≠ 0 → g.target P F d=J) :
    g.lastVisit P h σ ≤ age g P F T J := by
  obtain ⟨d,hd,he⟩ := last_paid hh hσ
  rw [he,Net.death,use_name h₀ hh,during,age,sum_filter]
  apply sum_le_sum
  intro r _
  rw [timeAt]
  split
  next hw => rw [ite_eq_left (occupied_iff.mpr ⟨d,h1 d hd,hw⟩)]
  next => split;exact r.pos.le;exact le_rfl
end Era
end
end R67
