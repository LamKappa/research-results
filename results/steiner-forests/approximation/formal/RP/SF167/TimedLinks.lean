import RP.SF167.Groups
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {P Q H K : Finset E} {h : History E}
variable {Z L K' U' : Finset (TrialID V E)} {i' : TrialID V E}
variable {Y : ℚ}


/-- Every virtual edge is individually capped by the two end prizes.
There is no such constraint on a real ID. -/
def usable (P : Finset E) (h : History E) (p : V → ℚ) (a : TrialID V E) :=
  a.isRight → g.walk (finalIds h P) (g.overlay.ends a).1 (g.overlay.ends a).2 ∧
    g.virtualFee h P a ≤ p (g.overlay.ends a).1 ∧
    g.virtualFee h P a ≤ p (g.overlay.ends a).2

instance usableDec (P : Finset E) (s : History E) (p : V → ℚ) (i : TrialID V E) :
    Decidable (g.usable P s p i) := by unfold usable;infer_instance

def ready (P : Finset E) (h : History E) (p : V → ℚ) (Z : Finset (TrialID V E)) :=
  ∀ a ∈ Z, g.usable P h p a

def dated (P : Finset E) (h : History E) (p : V → ℚ) (S : Finset V)
    (a : TrialID V E) :=
  a.isRight ∧ (g.overlay.ends a).1 ∈ S ∧ (g.overlay.ends a).2 ∈ S ∧
    (¬g.walk P (g.overlay.ends a).1 (g.overlay.ends a).2) ∧ g.usable P h p a

omit [Fintype V] [DecidableEq V] in
theorem fee_step (hc : i'.isRight) (hg : ¬g.walk P (g.overlay.ends i').1 (g.overlay.ends i').2)
    (i : E) (t : ℚ) (h : History E) :
    g.virtualFee (.tick i t h) P i' = g.virtualFee h (insert i P) i' + 2*t := by
  rcases i' with a|⟨x,y⟩
  · contradiction
  · change ¬g.walk P x y at hg
    rw [virtualFee,virtualFee,untilJoined,ite_eq_right hg]
    ring

omit [Fintype V] [DecidableEq V] in
theorem fee_past (ha : g.walk P (g.overlay.ends i').1 (g.overlay.ends i').2)
    (h : History E) : g.virtualFee h P i' = 0 := by
  rcases i' with a|⟨x,y⟩
  · rfl
  · change g.walk P x y at ha
    simp [virtualFee,g.no_delay h ha]

theorem group_dates (h1 : g.Groups P h S p Z K' Y) :
    ∀ a ∈ K', g.dated P h p S a := by
  induction h1 with
  | done => simp
  | @step P i t h S B p Z L K Y _ _ hs _ _ hu _ hh ih =>
    intro a ha
    rcases mem_union.mp ha with hL|hK
    · obtain ⟨hc,hx,hy,hne,hw⟩ := (mem_filter.mp (hu hL)).2
      refine ⟨hc,hx,hy,hne,fun _ => ⟨g.lift_walk hw (final_sub _ _),?_⟩⟩
      have hp := (g.prize_balance (g.group_roster hh)).1
      rw [g.fee_step hc hne,g.fee_past hw,payNow,payNow,
        ite_eq_left hx,ite_eq_left hy]
      exact ⟨add_le_add (hp _) le_rfl,add_le_add (hp _) le_rfl⟩
    · obtain ⟨hc,hx,hy,hne,hf⟩ := ih _ hK
      obtain ⟨hw,b1,b2⟩ := hf hc
      have hne' := mt (fun h => g.lift_walk h (subset_insert i P)) hne
      refine ⟨hc,hs hx,hs hy,hne',fun _ => ⟨hw,?_⟩⟩
      rw [g.fee_step hc hne',payNow,payNow,ite_eq_left (hs hx),ite_eq_left (hs hy)]
      exact ⟨add_le_add b1 le_rfl,add_le_add b2 le_rfl⟩

theorem group_wait (h1 : g.Groups P h S p Z K' Y) : g.waiting P K' = K' := by
  apply filter_true_of_mem
  intro a ha
  have ht := g.group_dates h1 _ ha
  exact ⟨ht.1,ht.2.2.2.1⟩

omit [Fintype V] in
theorem ghost_union (h0 : ∀ a ∈ L, g.virtualFee h P a = 0) (K : Finset (TrialID V E)) :
    g.ghostBill h P (L ∪ K) = g.ghostBill h P K := by
  have he : K ⊆ L ∪ K := subset_union_right
  exact (sum_subset he (fun _ ha hn => h0 _ ((mem_union.mp ha).resolve_right hn))).symm

end
end R67.Net
