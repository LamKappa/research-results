import RP.SF165.Ledger.Orders
import RP.SF165.Ledger.Rescale
import RP.SF165.Ledger.Coupon
import RP.SF167.JointGroups

namespace R65.Ledger.Rails
noncomputable section
open R67 R67.Era R67.Era.Season R67.Era.Season.Tracks R67.Clusters Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {Y s t : ℚ} {T : Finset (Era V E)} {r q : Era V E}
    {J J' K L U C : Finset V} {i : Mask D} {d : D}
    {p : Finset V → D} {u v w : Bool}
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)

open R67.Era.Docket R67.Era.Season.Scene
variable [tune : Precision] (c : Season.Scene g P F h Y T)

def needs (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (p : Finset V → D) (r : Era V E) (J K : Finset V) (i : Mask D) :=
  (i (p J) ≠ 0 ∧ i (p K) ≠ 0) ∨
  (count g P F r J = 2 ∧ (count g P F r K = 2 ∨ Pricing.priority g P h i = true)) ∨
  2 < count g P F r K ∧ Rebate.Hold g P F h T K

omit tune in
theorem claims (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (ho : owners g P F (word g U)={J,K}) (hn : J≠K)
    (he : needs g P F h T p r J K (word g U)) : Meets g P F h T p J K := by
  rcases he with ⟨h₀,h₁⟩|⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · exact requestedBoth hr hu ho hn h₀ h₁
  · exact Or.inr (Or.inl ⟨hn,r,hr,U,hu,ho,h₀,h₁.imp_right
      ((Pricing.preferred hh (appears_public hc hr hu)).mp)⟩)
  exact Or.inr (Or.inr (Tracks.requested hc hr hu ho hn h₁.1 h₀))

structure Schedule (c : Season.Scene g P F h Y T) (p : Finset V → D) (n : ℕ) where
  other : Partition V
  split : Finset (Mask D)
  base : Grouped V (Supply.Grades.groups n) c.baseGroups
  pair : Grouped V (Supply.Grades.groups n) other
  publicRow : split ⊆ g.labels P h
  loss : ∑ i ∈ split,g.publicTime P h i ≤ 6*Cfg.ε*g.bill F
  stays : ∀ ⦃i⦄,i ∈ g.labels P h → c.known i → i ∉ split → ∀ ⦃J K⦄,
      owners g P F i={J,K} → Meets g P F h T p J K → together g P F other i

theorem budget {e : Finset V → ℚ}
    (h₁ : ∀ J,0≤e J) {n : ℕ} (hn : Season.threshold Season.rounds ≤ n)
    (h₂ : (n:ℚ)*(∑ J,e J) ≤ 6*Cfg.ε*∑ J,age g P F T J) :
    ∑ i ∈ univ.biUnion (c.exceptions e),g.publicTime P h i ≤ 6*Cfg.ε*g.bill F := by
  have hv := total_ages c.clock c.minimal c.history
  refine (c.entire_exception h₁).trans ?_
  calc
    _ ≤ 2*(n:ℚ)*(∑ J,e J) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num)) (sum_nonneg fun _ _ => h₁ _)
    _ ≤ _ := by linarith only [h₂,mul_le_mul_of_nonneg_left hv Cfg.ε_pos.le]

theorem build (hp : Last g P F T p) {n : ℕ} (hn : Season.threshold Season.rounds ≤ n) :
    Nonempty (Schedule c p n) := by
  obtain ⟨f,hf,e,he,hcut,hlim⟩ := variable_groups (thin c.clock c.history hp) c.floor.1
    (age_nn g P F T) c.reached_floor n
  refine ⟨⟨classes f,univ.biUnion (c.exceptions e),
    grow_groups c.group_base ((initial_fits hn).trans (R65.Ledger.quota n)),by_class hf,
    biUnion_subset.mpr (fun _ _ => filter_subset ..),budget c he hn hlim,?_⟩⟩
  intro i hi hk hm J K hj hR
  have h₁ : J ∈ owners g P F i := by rw [hj];exact mem_insert_self ..
  have h₂ : K ∈ owners g P F i := by rw [hj];exact mem_insert_of_mem (mem_singleton_self _)
  apply class_pair hj
  by_contra hne
  rcases hcut J K hR hne with h'|h'
  · exact hm (c.excluded hi hk h₁ h₂ h')
  rw [min_comm] at h'
  exact hm (c.excluded hi hk h₂ h₁ h')

variable {c}
theorem Schedule.kept {n : ℕ} (B : Schedule c p n) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (ho : owners g P F (word g U)={J,K}) (hn : J≠K)
    (hk : c.known (word g U)) (hz : word g U ∉ B.split)
    (he : needs g P F h T p r J K (word g U) ∨ needs g P F h T p r K J (word g U)) :
    together g P F B.other (word g U) := by
  rcases he with h|h
  · exact B.stays (appears_public c.clock hr hu) hk hz ho (claims c.clock c.history hr hu ho hn h)
  have hp := ho.trans (pair_comm ..)
  exact B.stays (appears_public c.clock hr hu) hk hz hp (claims c.clock c.history hr hu hp hn.symm h)

end
end R65.Ledger.Rails
