import RP.SF167.Lineage
namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}

namespace Season.Scene
open Parcel Docket Sweep
variable [tune : Precision]
    {a : Scene g P F h Y T} {cfg : Setup} {Q : Partition V} {X : Finset (Mask D)}

def Usable (cfg : Setup) := seats ≤ cfg.n ∧ room cfg ∧ cfg.C.lamp.M = rangePrice

def space (cfg : Setup) :=
  25 * threshold rounds ≤ cfg.n ∧ room cfg ∧ cfg.C.lamp.M = rangePrice

variable {K : Finset V}
def request (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (r : Era V E) (J K : Finset V) (i : Mask D) :=
  (count g P F r J=2 ∧ (count g P F r K=2 ∨ Pricing.priority g P h i=true)) ∨
  (2 < count g P F r K ∧ chosenLast g P F h T K)

theorem contacts_needed (a : Scene g P F h Y T) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (ho : owners g P F (word g U)={J,K}) (hn : J≠K)
    (he : request g P F h T r J K (word g U)) : Tracks.contacts g P F h T J K := by
  rcases he with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · exact Or.inl ⟨hn,r,hr,U,hu,ho,h₀,h₁.imp_right
      ((Pricing.preferred a.history (appears_public a.clock hr hu)).mp)⟩
  exact Or.inr (Tracks.requested a.clock hr hu ho hn h₁.1 h₀)

structure Comparison (a : Scene g P F h Y T) (cfg : Setup) where
  other : Partition V
  lostRows : Finset (Mask D)
  base : Grouped V cfg.b a.baseGroups
  matchRows : a.Matches cfg (Tracks.contacts g P F h T) other lostRows

theorem compare_groups [Nonempty V] (a : Scene g P F h Y T) (hm : space cfg) :
    Nonempty (Comparison a cfg) := by
  have hn : threshold rounds ≤ cfg.n :=
    (Nat.le_mul_of_pos_left _ (by decide : 0<25)).trans hm.1
  obtain ⟨G,Z,hZ⟩ := a.for_thin (Tracks.sparse_family a.clock a.history) hn hm.2.1
  exact ⟨⟨G,Z,a.base_fits hn hm.2.1,hZ⟩⟩

theorem Comparison.covers (B : Comparison a cfg) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (ho : owners g P F (word g U)={J,K}) (hn : J≠K)
    (hk : a.known (word g U)) (hz : word g U ∉ B.lostRows)
    (he : request g P F h T r J K (word g U) ∨ request g P F h T r K J (word g U)) :
    together g P F B.other (word g U) :=
  every_pair B.matchRows (appears_public a.clock hr hu) hk hz ho
    (he.imp (a.contacts_needed hr hu ho hn)
      (a.contacts_needed hr hu (ho.trans (pair_comm ..)) hn.symm))

omit tune in
theorem same_pure {n : ℕ} (hg : Grouped V n Q)
    (h₁ : owners g P F i={J}) : together g P F Q i := by
  have hx : J ∈ Q.biUnion id := hg.whole.symm ▸ mem_univ J
  obtain ⟨Z,hz,hJ⟩ := mem_biUnion.mp hx
  exact ⟨Z,hz,by rw [h₁];exact singleton_subset_iff.mpr hJ⟩
end Season.Scene
end
end R67.Era
