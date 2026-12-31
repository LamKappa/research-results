import BOne.Reverse

/-! Reconstruct a row from a view by filling all hidden bits by zeros.
The known row and eligibility of a view do not depend on this fill. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne
open BOne.Layout Finset

variable {T I G H E U : Type} [AddCommGroup T] [AddCommGroup G] [DecidableEq I]
  [Fintype I] [AddCommGroup H] [AddCommGroup E] [AddCommGroup U]
  {L : Layout T I G}

def Layout.blank (L : Layout T I G) {d : G} (v : L.Views d) :=
  L.pack d ⟨v.1,(fun _ => false),v.2⟩

theorem Layout.view_blank (d : G) (v : L.Views d) : L.view d (L.blank v) = v := by
  obtain ⟨t,z⟩ := v
  have eq := congrArg Prod.fst ((Word3.Orbit.splitEquiv (L.mask t) (L.next d t)).apply_symm_apply
    (z,fun _ => false))
  exact congrArg (Sigma.mk t : L.View d t → L.Views d) eq

theorem Block.same_canonical (B : Block L H E U) {w v : Word T I}
    (h : L.rowPart w = L.rowPart v) : B.canonical w ↔ B.canonical v := by
  rw [Block.canonical,Block.canonical,h,B.decode.same_row h]

namespace Screen
variable {s : ℕ}
abbrev Words (T I : Type) (s : ℕ) := Fin s → Word T I
abbrev Looks (L : Layout T I G) (d : Fin s → G) := (i : Fin s) → L.Views (d i)
abbrev Visible (L : Layout T I G) (A : Finset (Fin s → G)) :=
  Σ d : ↥A, Looks L d.1

def see (L : Layout T I G) (d : Fin s → G) (w : Words T I s) : Looks L d :=
  fun i => L.view (d i) (w i)

def representative {d : Fin s → G} (v : Looks L d) : Words T I s :=
  fun i => L.blank (v i)

def moved (L : Layout T I G) (d : Fin s → G) (w : Words T I s) : Words T I s :=
  fun i => L.move (d i) (w i)

variable (B : Block L H E U)
def decode (w : Words T I s) := (B.encoding.blocks s).get w
def good (w : Words T I s) := ∀ i, B.canonical (w i)

theorem eq_part (d : Fin s → G) (w : Words T I s) (i : Fin s) :
    L.rowPart (representative (see L d w) i) = L.rowPart (w i) :=
  (Layout.same_view (L.view_blank (d i) _)).1

theorem read (d : Fin s → G) (w : Words T I s) :
    (decode B (representative (see L d w))).1 = (decode B w).1 := by
  have h (i : Fin s) := B.decode.same_row (eq_part (L:=L) d w i)
  exact Prod.ext (Prod.ext (funext fun i => congrArg (fun r => r.1.1) (h i))
      (funext fun i => congrArg (fun r => r.1.2) (h i)))
    (funext fun i => congrArg Prod.snd (h i))

theorem valid (d : Fin s → G) (w : Words T I s) :
    good B (representative (see L d w)) ↔ good B w :=
  forall_congr' fun i => B.same_canonical (eq_part d w i)

theorem good_put (x : Pt (Fin s → H) (Fin s → E) (Fin s → U)) :
    good B ((B.encoding.blocks s).put x) :=
  fun _ => B.canonical_put _

theorem backward {d : Fin s → G} {w v : Words T I s}
    (h : see L (-d) (moved L d w) = see L (-d) (moved L d v)) :
    (decode B (moved L d w)).1 = (decode B (moved L d v)).1 := by
  have hi (i : Fin s) := B.decode.same_row (Layout.back (d:=d i) (congrFun h i)).1
  exact Prod.ext (Prod.ext (funext fun i => congrArg (fun r => r.1.1) (hi i))
      (funext fun i => congrArg (fun r => r.1.2) (hi i)))
    (funext fun i => congrArg Prod.snd (hi i))

theorem recover {d : Fin s → G} {w v : Words T I s}
    (h : see L (-d) (moved L d w) = see L (-d) (moved L d v))
    (hw : good B w) (hv : good B v) (hr : (decode B w).1 = (decode B v).1) :
    w = v := by
  funext i
  apply B.from_reverse (d:=d i) (hw i) (hv i) _ (congrFun h i)
  exact congrArg (fun r => ((r.1.1 i,r.1.2 i),r.2 i)) hr

variable [Fintype T]

theorem visible_card (A : Finset (Fin s → G)) :
    Fintype.card (Visible L A) = ∑ d ∈ A, (Windows.tensor B.windows d).views := by
  unfold Visible
  rw [Fintype.card_sigma,← Finset.sum_attach A]
  refine sum_congr rfl fun d _ => ?_
  rw [Windows.views_tensor]
  unfold Looks
  rw [Fintype.card_pi]
  refine prod_congr rfl fun i _ => ?_
  unfold Views
  rw [Fintype.card_sigma]
  rfl

end Screen
end BOne
