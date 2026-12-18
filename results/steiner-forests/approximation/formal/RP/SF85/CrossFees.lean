import RP.SF85.OpenTips
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}


omit tune [DecidableEq D] [Fintype E] in
theorem dense_one (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (ho : owners g P F (word g U)={J}) (hn : g.width F (Net.tag U)=1)
    (t₀ : Docket g P F h Y T) : g.width (tree g P F J) (Net.tag U)=1 :=
  t₀.tree_one hr hu (by rw [ho];simp)
    (by rw [ho,card_singleton];exact hn)

namespace Board
variable (v : Board a cfg s₀ τ)
theorem quiet (u₁ : Supply a cfg s₀ τ) (c : Policy g P F T)
    (h0 : ¬a.latePoint r U) (he : a.cap J<count g P F r J)
    (hp : a.desks c J ⊆ a.pivot J) :
    ∀ d ∈ (u₁.ledger c).roots J,word g U d=0 :=
  fun _ h => (u₁.ledger c).unmarked (a.safe_at u₁ c h0 he hp) h

theorem basic_slot (u₁ : Supply a cfg s₀ τ) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (h0 : ¬a.latePoint r U) (he : a.early (word g U) J)
    (hI : word g U ∈ u₁.eligible) :
    word g U ∈ (u₁.ledger v.full).entries J := by
  refine mem_filter.mpr ⟨hI,he,?_⟩
  rw [v.all_desks]
  exact a.no_charge hr hu he h0

theorem available (u₁ : Supply a cfg s₀ τ) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (h0 : ¬a.latePoint r U) (he : a.early (word g U) J)
    (hI : word g U ∈ u₁.eligible) (hn : g.width F (Net.tag U) ≤ 2) :
    (if g.width F (Net.tag U)=2 ∧ a.passes J U then u₁.price (word g U)
      else min (u₁.price (word g U)) p) ≤ u₁.proceeds v.full r U := by
  have hs := v.basic_slot u₁ hr hu h0 he hI
  have hx := a.safe_at u₁ v.full h0 (a.early_at hr hu he) (by rw [v.all_desks])
  have ht := (u₁.cover v.full).for_item hr hu hs hx hn he.1
  have hm : (u₁.ledger v.full).visiting J U ↔ a.passes J U := by
    simp only [visiting,trunk,Supply.ledger,v.all_desks,passes]
  simpa only [slope,hm,show (u₁.ledger v.full).rate=u₁.price from rfl,
     Supply.proceeds] using ht

theorem absent (u₁ : Supply a cfg s₀ τ) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (h0 : ¬a.latePoint r U) (he : a.early (word g U) J)
    (hI : word g U ∉ u₁.eligible) (hn : g.width F (Net.tag U) = 1) :
    min p (u₁.offset (word g U)) ≤ u₁.proceeds v.full r U := by
  apply (u₁.cover v.full).absent hr hu (dense_one hr hu he.1 hn (u₁.ledger v.full))
    (quiet _ _ h0 (a.early_at hr hu he) (by rw [v.all_desks]))
  exact fun h => hI (mem_filter.mp h).1

def small (v : Board a cfg s₀ τ) (i : Mask D) := v.dial.guaranteed i
def pay (v : Board a cfg s₀ τ) (i : Mask D) := v.dial.reserve i

theorem q_one (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (h0 : ¬a.latePoint r U) (he : a.early (word g U) J)
    (hn : g.width F (Net.tag U) = 1) :
    min p (v.small (word g U)) ≤ v.long.proceeds v.full r U := by
  unfold small Rates.Pool.guaranteed
  split
  next ht =>
    have hx := v.available v.long hr hu h0 he ht (by omega)
    simpa only [hn,show (1:ℕ)≠2 by decide,false_and,ite_false,min_comm p,show v.long.price=v.dial.reserve from rfl]
      using hx
  next ht => exact v.absent v.long hr hu h0 he ht hn

def double (a : Scene g P F h Y T) (J U : Finset V) (x : ℚ) :=
  if a.passes J U then x else min p x

theorem q_two (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (h0 : ¬a.latePoint r U) (he : a.early (word g U) J)
    (hn : g.width F (Net.tag U) = 2) :
    double a J U (v.pay (word g U)) ≤ v.long.proceeds v.full r U := by
  by_cases ht : word g U ∈ v.dial.active
  · have hx := v.available v.long hr hu h0 he ht hn.le
    simp only [hn,true_and] at hx
    unfold double pay
    rw [min_comm p]
    exact hx
  have heq : v.pay (word g U)=0 := ite_eq_right ht
  rw [heq,double,min_eq_right p_pos.le,ite_self]
  exact v.long.nonnegative _ hr hu
end Board
end Scene
end Season
end Era
end
end R85
