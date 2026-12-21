import Word3.ProbeStages

/-! The directory cost for actual candidate stages. The expansion bound
only uses the cheap second screen, so a subsequent rejection still pays
for every test it reached. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
namespace Word3.Probe.Axes
open Orbit Orbit.Shifts

variable {p m a z : ℕ}

variable [Fact p.Prime] {b : Fixed p (25*m)} {α : Type} [DecidableEq α]
    {m₀ v : ℕ} (X : Rank.Data α p m₀)

def expansion (b : Fixed p (25*m)) (L : Physical p m a α v) :=
  levelWork b L (Nat.le_of_lt_succ (selected p m a v).isLt) true

theorem paid (h : Grid p m a z) (hb : Ready b) (L : Physical p m a α v)
    (hl : Bounded L z) (hv : v ≤ tailRows p m a) (hq : actualW b L ≤ z^29368018) :
    expansion b L ≤ z^29369406 := by
  let hj := Nat.le_of_lt_succ (selected p m a v).isLt
  unfold expansion levelWork
  refine (full_work b (candidate b a) L (rightAt p m a) (leftAt p m a v) hj).trans_le ?_
  have he := increase h.large (level_count_bound h hb L hl hv hj)
    (relax h.pos hq (by decide : 29368018 ≤ 29369405))
  rw [show 29369405+1 = 29369406 by decide] at he
  exact he

theorem paid_after (h : Grid p m a z) (hb : Ready b) (hx : Input X z)
    (hv : v ≤ tailRows p m a) :
    expansion b (after b a X v) ≤ z^29369406 :=
  paid h hb _ (bounded X h hx _) hv (work_after X h hb hx hv)

theorem paid_pruned (h : Grid p m a z) (hb : Ready b) (hx : Input X z)
    (hv : v ≤ tailRows p m a) {s t : Finset α} (hs : s ⊆ X.left) (ht : t ⊆ X.right) :
    expansion b ((after b a X v).trim s t X.target) ≤ z^29369406 := by
  have h₀ := bounded X h hx (step b a X v)
  let L := after b a X v
  have h₁ : Bounded (L.trim s t X.target) z :=
    ⟨⟨(Finset.card_le_card hs).trans h₀.left,(Finset.card_le_card ht).trans h₀.right,h₀.target⟩,
      fun i => (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (h₀.x i),
      fun i => (Finset.card_le_card (Finset.filter_subset_filter _ ht)).trans (h₀.y i),h₀.c⟩
  apply paid h hb _ h₁ hv
  exact (W_mono b (candidate b a) L _ _ hs ht (Finset.Subset.refl _) _).trans
    (work_after X h hb hx hv)

instance decCheap (b : Fixed p (25*m)) (a v : ℕ) (i : Rank.Index p m₀ (2*rankOrder)) :
    Decidable (cheap b a X v i) := by unfold cheap;infer_instance

def sweep (b : Fixed p (25*m)) (a : ℕ) (X : Rank.Data α p m₀) (v : ℕ)
    (i : Rank.Index p m₀ (2*rankOrder)) :=
  countSchedule b (tried b a X v i) +
    if cheap b a X v i then expansion b (tried b a X v i) else 0

theorem paid_trial (h : Grid p m a z) (hb : Ready b) (hx : Input X z)
    (hv : v+1 ≤ tailRows p m a) (i : Rank.Index p m₀ (2*rankOrder)) :
    sweep b a X v i ≤ z^29369408 := by
  let L := tried b a X v i
  have hL : Bounded L z := bounded X h hx _
  have h₁ := all_count_bound h hb L hL hv
  have h₂ : (if cheap b a X v i then expansion b L else 0) ≤ z^29369407 := by
    split
    · rename_i hi
      exact relax h.pos (paid h hb L hL hv (work_trial X h hb hx hv i hi)) (by decide)
    · exact Nat.zero_le _
  have he := increase h.large h₁ h₂
  rw [show 29369407+1 = 29369408 by decide] at he
  exact he

end Word3.Probe.Axes
