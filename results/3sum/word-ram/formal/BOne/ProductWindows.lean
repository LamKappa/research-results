import BOne.Windows
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-! Independent letter choices over all repeated coordinates.
Orders of tag and mask enumeration are explicitly interchangeable. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne
open Finset

variable {H E U W O G : Type} [AddCommGroup H] [AddCommGroup E]
    [AddCommGroup U] [AddCommGroup G] {s : ℕ}

def axis {s : ℕ} (r : Fin s → Ax H E U) :
    Ax (Fin s → H) (Fin s → E) (Fin s → U) :=
  ((fun i => (r i).1.1, fun i => (r i).1.2),fun i => (r i).2)

def points (s : ℕ) :
    Pt (Fin s → H) (Fin s → E) (Fin s → U) ≃ (Fin s → Pt H E U) where
  toFun p k := (((p.1.1.1 k,p.1.1.2 k),p.1.2 k),p.2 k)
  invFun x := (axis (fun k => (x k).1),fun k => (x k).2)
  left_inv _ := rfl
  right_inv _ := rfl

namespace Encoding
def blocks (R : Encoding (Pt H E U) W O G) (s : ℕ) :
    Encoding (Pt (Fin s → H) (Fin s → E) (Fin s → U)) (Fin s → W) (Fin s → O) (Fin s → G) where
  put p k := R.put (points s p k)
  get w := (points s).symm fun k => R.get (w k)
  left p := by
    have h : (fun k => R.get (R.put (points s p k))) = points s p :=
      funext fun k => R.left _
    simp only [h,Equiv.symm_apply_apply]
  orbit p k := R.orbit (points s p k)
  label p k := R.label (points s p k)
  rep o k := R.rep (o k)
  move d w k := R.move (d k) (w k)
  shift d e w := funext fun k => R.shift (d k) (e k) (w k)
  place p := funext fun k => R.place (points s p k)
end Encoding

namespace Windows
variable {R : Encoding (Pt H E U) W O G}
  (L : ∀ d, Windows R d) (d : Fin s → G)

abbrev Tag := (k : Fin s) → (L (d k)).I
abbrev Masks (q : Tag L d) := (k : Fin s) → (L (d k)).M (q k)
abbrev Observed (q : Tag L d) := (k : Fin s) → (L (d k)).Z (q k)

def components (w : Fin s → W) (k : Fin s) : (L (d k)).Parcel :=
  (L (d k)).join.symm (w k)

def unpack : (Σ q : Tag L d, Masks L d q × Observed L d q) ≃
    ((k : Fin s) → (L (d k)).Parcel) where
  toFun a k := ⟨a.1 k,a.2.1 k,a.2.2 k⟩
  invFun w := ⟨fun k => (w k).1,fun k => (w k).2.1,fun k => (w k).2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def arrange : (Σ q : Tag L d, Masks L d q × Observed L d q) ≃ (Fin s → W) :=
  (unpack L d).trans (Equiv.piCongrRight fun k => (L (d k)).join)

def split (q : Tag L d) :
    SplitKeys (Fin s → H) (Fin s → E) (Fin s → U) (Masks L d q) (Observed L d q) where
  row z := axis (fun k => ((L (d k)).data (q k)).row (z k))
  source z k := ((L (d k)).data (q k)).source (z k)
  l m := axis (fun k => ((L (d k)).data (q k)).l (m k))
  l₀ m k := ((L (d k)).data (q k)).l₀ (m k)
  r z := axis (fun k => ((L (d k)).data (q k)).r (z k))
  r₀ z k := ((L (d k)).data (q k)).r₀ (z k)

def tensor : Windows (R.blocks s) d where
  I := Tag L d
  M := Masks L d
  Z := Observed L d
  data := split L d
  join := arrange L d
  before q m z := by
    apply (points s).injective
    funext k
    exact (L (d k)).before (q k) (m k) (z k)
  after q m z := by
    apply (points s).injective
    funext k
    exact (L (d k)).after (q k) (m k) (z k)

def views {d : G} (w : Windows R d) := ∑ i, Fintype.card (w.Z i)
def missing {d : G} (w : Windows R d) := ∑ i, Fintype.card (w.M i)

theorem views_tensor : (tensor L d).views = ∏ k, (L (d k)).views := by
  change ∑ i : Tag L d, Fintype.card (Observed L d i) = _
  simp only [views, Observed, Fintype.card_pi, Fintype.prod_sum]

theorem missing_tensor : (tensor L d).missing = ∏ k, (L (d k)).missing := by
  change ∑ i : Tag L d, Fintype.card (Masks L d i) = _
  simp only [missing, Masks, Fintype.card_pi, Fintype.prod_sum]

theorem masks_le {h : ℕ}
    (hh : ∀ e i, Fintype.card ((L e).M i) ≤ h) (q : Tag L d) :
    Fintype.card (Masks L d q) ≤ h^s := by
  unfold Masks
  rw [Fintype.card_pi]
  exact (prod_le_prod (fun k _ => hh (d k) (q k))).trans_eq (by simp)

end Windows
end BOne
