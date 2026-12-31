import RP.SF165.Stop.Detached
import RP.SF165.Stop.PeakDrop

/-! A single physical deletion works simultaneously for every
admissible repricing of the same claimed set. No class splitting or
private copies can create a free path between two old classes. -/

namespace R65.Stop.NetCost
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v : V} {p q : V → ℚ} {a b t : ℚ}

variable {P G J : Finset E} {u z a₀ b₀ : V} {e : E}

variable {W : Finset V} {d : V → ℚ}

def senior (M : Finset V) (d : V → ℚ) (x : V) := M.filter fun u => d x ≤ d u

structure Request (g : Net V E D) (F : Finset E) (S M W : Finset V) (p d : V → ℚ) : Prop where
  forest : g.forest F
  touched : M ⊆ S
  channel : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → 0 < d x → d x ≤ d y → g.walk F x y →
    ∃ T, Channel g F S (W ∪ senior M d x) p x y (d x) T

structure Funds (S M : Finset V) (p d q : V → ℚ) : Prop where
  nonneg : ∀ v, 0 ≤ q v
  cap : ∀ v ∈ S, q v ≤ p v
  pay : ∀ v ∈ M, d v ≤ q v

structure Addition (g : Net V E D) (F H : Finset E) (S M W : Finset V)
    (p d : V → ℚ) (P : Finset V) (R : Finset E) : Prop where
  sub : R ⊆ F
  paths : ∀ u ∈ W, ∀ v ∈ W, g.walk F u v →
    g.overlay.walk (link g H R P) u v
  rule : ∀ q, Funds S M p d q →
    g.bill R + rent g.overlay (link g H R P) S q + (∑ v ∈ P, d v) ≤
      g.bill F + rent g F S q + rent g H P q

theorem start (g : Net V E D) (F H : Finset E) (S M W : Finset V) (p d : V → ℚ) :
    Addition g F H S M W p d ∅ F := by
  refine ⟨Subset.refl _,fun _ _ _ _ he => given _ _ _ he,?_⟩
  intro q hq
  have hh : rent g.overlay (link g H F ∅) S q ≤ rent g F S q :=
    upper hq.nonneg fun B hb hi => lower hb
      (show g.independent F B from fun _ hx _ hy he => hi _ hx _ hy (given _ _ _ he)) _
  rw [sum_empty,add_zero]
  exact (add_le_add le_rfl hh).trans (le_add_of_nonneg_right (nonneg ..))

theorem retain (h : Addition g F H S M W p d A R) (hx : x ∉ A)
    (hc : ∀ q, Funds S M p d q →
      rent g.overlay (link g H R (insert x A)) S q + d x + rent g H A q ≤
      rent g.overlay (link g H R A) S q + rent g H (insert x A) q) :
    Addition g F H S M W p d (insert x A) R := by
  refine ⟨h.sub,fun u hu v hv hw =>
    g.overlay.lift_walk (h.paths u hu v hv hw) (link_mono _ _ (Subset.refl _) (subset_insert _ _)),?_⟩
  intro q hq
  rw [sum_insert hx]
  linarith only [hc _ hq,h.rule _ hq]

theorem repeat_contact (h : Addition g F H S M W p d A R) (hx : x ∉ A)
    (hM : A ⊆ M) (hnew : x ∈ M) (hn : ∀ v ∈ A, d x ≤ d v)
    (hr : Request g F S M W p d) (hz : z ∈ A) (hw : g.walk H x z)
    (hreal : ¬g.overlay.walk (link g H R A) x z) :
    Addition g F H S M W p d (insert x A) R := by
  apply retain h hx
  intro q hq
  have hd := joined_drop hq.nonneg (link_mono g H (Subset.refl R) (subset_insert x A))
    (hr.touched hnew) (hr.touched (hM hz)) hreal
    (paid (mem_insert_self ..) (mem_insert_of_mem hz) hw R) (hq.pay _ hnew)
    ((hn z hz).trans (hq.pay _ (hM hz)))
  exact add_le_add hd (mono hq.nonneg (subset_insert x A) _ _)

theorem first_contact (h : Addition g F H S M W p d A R) (hx : x ∉ A)
    (hnew : x ∈ M) (hz : ∀ z ∈ A, ¬g.walk H x z) :
    Addition g F H S M W p d (insert x A) R := by
  apply retain h hx
  intro q hq
  have hd := monotone hq.nonneg (link_mono g H (Subset.refl R) (subset_insert x A)) g.overlay S
  linarith only [hd,hq.pay _ hnew,first_peak hq.nonneg hz]

theorem idle_contact (h : Addition g F H S M W p d A R) (hx : x ∉ A) (hz : d x ≤ 0) :
    Addition g F H S M W p d (insert x A) R := by
  apply retain h hx
  intro q hq
  exact add_le_add ((add_le_of_nonpos_right hz).trans
    (monotone hq.nonneg (link_mono _ _ (Subset.refl R) (subset_insert x A)) _ _))
    (mono hq.nonneg (subset_insert x A) _ _)

end
end R65.Stop.NetCost
