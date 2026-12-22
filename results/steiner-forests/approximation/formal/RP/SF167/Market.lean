import RP.SF167.UniformBound
import RP.SF167.Random

/-! One public front for the two types of execution. The price-and-history
comparison below does not assume a bound on any recursive subsolution. -/
namespace R67
open Finset Module Submodule
open scoped Classical
noncomputable section

structure Market (E D : Type) where
  stop : Finset E
  count : ℕ
  bid : Fin count → Bid E D
  mass : Fin count → ℚ
  nn : ∀ i, 0 ≤ mass i

namespace Net
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq E]
  (g : Net V E D)
def publicTime (P : Finset E) (h : History E) :=
  g.exposure (g.records h P 0).get univ
theorem public_nn (P : Finset E) (h : History E) (j : Mask D) :
    0 ≤ g.publicTime P h j := by
  unfold publicTime exposure
  exact sum_nonneg fun i _ => ((g.records h P 0).get i).pos.le
theorem sum_public {P : Finset E} {h : History E} (hs : g.Progress P g.cost h) :
    (∑ σ, g.publicTime P h σ) = g.volume h P := by
  let a := g.records h P 0
  have eq : counted univ (g.word a.get) univ = univ := by simp [counted]
  have h1 := sum_counted univ (g.word a.get) univ (duration a.get)
  rw [eq] at h1
  exact h1.trans ((sum_get a Stamp.len).trans (g.record_total hs 0))
end Net

namespace Market
variable {V E D : Type} [DecidableEq E] [Fintype D]
  (M : Market E D) (g : Net V E D)

def prices (i : Fin M.count) := g.bill (M.bid i).buy
def C := ∑ i, M.mass i * M.prices g i
def v := Bid.fraction M.bid M.mass
def earned (w : Mask D → ℚ) := ∑ σ, w σ * M.v σ
def packed (y : Mask D → ℚ) :=
  Pack.table M.bid M.mass (M.prices g) (fun j => refundCap * y j)
def combo (y : Mask D → ℚ) (t : Slot) :=
  Bid.pool M.bid (Pack.chosen (M.packed g y) t)

def batches (y : Mask D → ℚ) : Menu E where
  stop := M.stop
  count := slots
  purchase t := (M.combo g y t).buy
  mass _ := unit
  nn _ := unit_pos.le

def singles : Menu E where
  stop := M.stop
  count := M.count
  purchase i := (M.bid i).buy
  mass := M.mass
  nn := M.nn

structure Local (P : Finset E) (y : Mask D → ℚ) (Y : ℚ) : Prop where
  stop : g.completes P M.stop
  cap : g.bill M.stop ≤ 2*Y
  cert : ∀ i, Bid.certified g P (M.bid i)
  names : ∀ i, (0:Mask D) ∉ (M.bid i).claim
  price : ∀ i, ∃ σ ∈ (M.bid i).claim, 0 < y σ
  one : ∀ i, M.mass i ≤ 1
  total : ∀ σ, M.v σ ≤ massCap
  settled : M.C g ≤ quoteCap*massCap*Y

variable {M g} {P : Finset E} {y : Mask D → ℚ} {Y : ℚ}
theorem Local.real_bound (h : M.Local g P y Y) : M.C g ≤ quoteCap*massCap*Y := h.settled

theorem Local.strict {Z : R → Stamp V} {A : Finset R}
    (book : g.Funded P Z A) (h : M.Local g P (g.exposure Z A) Y) (i : Fin M.count) :
    P ⊂ P ∪ (M.bid i).buy := by
  obtain ⟨σ,hc,hp⟩ := h.price i
  obtain ⟨b,hb,hn⟩ := Bid.noticed (h.cert i) hc (fun hz => h.names i (hz ▸ hc))
  obtain ⟨j,hj⟩ : (fiber A (g.word Z) σ).Nonempty := by
    by_contra h0
    unfold Net.exposure at hp
    rw [not_nonempty_iff_eq_empty.mp h0,sum_empty] at hp
    exact (lt_irrefl _ hp)
  obtain ⟨ha,he⟩ := mem_filter.mp hj
  refine ⟨subset_union_left,?_⟩
  intro hsub
  have hl : g.closed (M.bid i).buy (Z j).cut :=
    fun e h1 => book.old j ha e (hsub (mem_union_right _ h1))
  rw [← he] at hn
  exact hn (g.mask_orthogonal ((h.cert i).1 _ hb) (book.old _ ha) hl)


theorem Local.revenue_margin (h : M.Local g P y Y) :
    J/B₀*(refundCap*massCap*M.C g) ≤ J/B₀*(refundCap*massCap*(quoteCap*massCap))*Y := by
  have hc := h.real_bound
  unfold J B₀ refundCap massCap at *
  linarith only [hc]


end Market
end
end R67
